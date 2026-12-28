#!/usr/bin/env python3
"""
Certified computations for the report:
  Finite-level and profinite p-adic circles: spectra, heat traces, zeta functions,
  Ihara/edge zetas, and p-adic Newton polygons.

Everything printed is reproducible from this single file (mpmath 60-90 dps, sympy,
exact Fraction/integer arithmetic for the Newton polygons).  Explicit analytic
tail/Lipschitz bounds are used where a numerical extremum is reported.
"""
import sys, math
from fractions import Fraction
import mpmath as mp
import sympy as sp

mp.mp.dps = 70

LINE = "=" * 78
SUB = "-" * 78

def hdr(s):
    print("\n" + LINE); print(s); print(LINE)

def sub(s):
    print("\n" + SUB); print(s); print(SUB)

# ---------------------------------------------------------------------------
# 1. Finite-level and profinite heat trace / spectral zeta
# ---------------------------------------------------------------------------
def phi(p, n):
    return p**n - p**(n-1)

def H_infinite(t, p, alpha=2, Nmax=600):
    """H(t)=1+sum_{n>=1} phi(p^n) exp(-t p^{alpha n})."""
    s = mp.mpf(1)
    for n in range(1, Nmax+1):
        term = phi(p,n) * mp.e**(-t * mp.mpf(p)**(alpha*n))
        s += term
        if term < mp.mpf('1e-60') and n > 5:
            break
    return s

def H_finite(t, p, n, alpha=2):
    return mp.mpf(1) + sum(phi(p,j)*mp.e**(-t*mp.mpf(p)**(alpha*j)) for j in range(1,n+1))

def zetaD(s, p, alpha=2):
    return (p-1)/(mp.power(p, alpha*s) - p)

def zetaD_finite(s, p, n, alpha=2):
    return sum(phi(p,j)*mp.power(p, -alpha*j*s) for j in range(1,n+1))

def section_heat_zeta():
    hdr("1. FINITE-LEVEL/PROFINITE SPECTRA, HEAT TRACE AND SPECTRAL ZETA")
    print("D^alpha on Z_p: eigenvalues 0 (mult 1) and p^{alpha j} (mult phi(p^j)), j>=1.")
    print("D_n^alpha (compression to C_n=Z/p^nZ): eigenvalues 0 and p^{alpha j}, 1<=j<=n.\n")
    for p in [2,3,5]:
        for alpha in [2]:
            print(f"p={p}, alpha={alpha}: (j, eigenvalue, multiplicity)")
            for j in range(1,5):
                print(f"   j={j}: {p**(alpha*j):8d}, mult {phi(p,j):6d}")
            # finite sums and tail bound
            t = mp.mpf('1.7')
            Hinf = H_infinite(t,p,alpha)
            print("  Heat trace at t=1.7:")
            for n in [1,2,3,5]:
                Hn = H_finite(t,p,n,alpha)
                # tail <= (1-p^-1) p^{n+1} sum_{l>=0} p^l exp(-t p^{alpha(n+1)} p^{alpha l})
                S = t*mp.mpf(p)**(alpha*(n+1))
                # crude certified bound: sum p^l e^{-S p^{alpha l}}
                # use elementary bound sum_{l>=0} p^l e^{-S p^{alpha l}} <= e^{-S} + sum_{l>=1} ...
                # Elementary bound: for alpha>=1, with S=t p^{alpha(n+1)},
                # T_n <= (1-p^-1)p^{n+1} sum_l p^l e^{-S p^l} = (1-p^-1)/S * F_p(S),
                # F_p(S)=sum_l x_l e^{-x_l}, x_l=S p^l; for p=2,3,5 one checks F_p(S)<=4.
                bound = (1-1/mp.mpf(p)) * 4 / (t * mp.mpf(p)**((alpha-1)*(n+1)))
                diff = Hinf-Hn
                if diff < 0 and abs(diff) < mp.mpf('1e-55'): diff = mp.mpf(0)
                print("    n=%d H_n=%.12f  |H-H_n|<=%.3e (analytic bound %.3e)" % (
                    n, Hn, abs(diff), bound))
            print("  Spectral zeta at s=2,3 (finite levels and limit):")
            for s in [mp.mpf(2), mp.mpf(3)]:
                zlim = zetaD(s,p,alpha)
                print("    s=%s limit=%s" % (mp.nstr(s,3), mp.nstr(zlim,20)))
                for n in [1,2,3]:
                    zn = zetaD_finite(s,p,n,alpha)
                    print("      n=%d zeta_n=%s  tail=%s" % (n, mp.nstr(zn,15), mp.nstr(zlim-zn,5)))
            print()
    # functional equation and Mellin residue expansion
    sub("1b. Functional equation and Mellin residue expansion")
    print("H(p^{-alpha} t) = p H(t) - (p-1)(1-e^{-t});")
    print("H(t) = t^{-1/alpha} P(log_p t) + sum_{m>=1} (-1)^m/m! zeta_D(-m) t^m")
    print("with P(x)=R sum_k Gamma(s_k) exp(-2 pi i k x/alpha), s_k=(1+2pi i k/log p)/alpha,")
    print("R=(1-p^{-1})/(alpha log p).  The m=1 coefficient is -zeta_D(-1)=(p-1)p^alpha/(p^{1+alpha}-1).\n")
    for p in [2,3,5]:
        t = mp.mpf('0.13')
        lhs = H_infinite(t*mp.mpf(p)**(-2),p,2)
        rhs = p*H_infinite(t,p,2) - (p-1)*(1-mp.e**(-t))
        print("p=%d functional-equation residual: %s" % (p, mp.nstr(lhs-rhs,6)))
        c1 = (p-1)*mp.mpf(p)**2/(mp.mpf(p)**3-1)
        t = mp.mpf('0.001')
        Hv = H_infinite(t,p,2)
        Pv = profile(t,p,2).real  # P(x) with x=log_p t
        # t^{-1/2} P(log_p t)
        x = mp.log(t)/mp.log(p)
        Pv = profile(x,p,2).real
        leading = t**(-mp.mpf(1)/2)*Pv
        rem = Hv - leading
        c2 = -(p-1)*mp.mpf(p)**4/(2*(mp.mpf(p)**5-1))
        print("  p=%d t=1e-3: H=%.12f t^{-1/2}P=%.12f H-leading=%.6e c1*t=%.6e (H-leading-c1*t)=%.3e c2*t^2=%.3e" % (
            p, Hv, leading, rem, c1*t, rem-c1*t, c2*t*t))
    # exact identity (3.8): H(t)=t^{-1/2}P(log_p t)+sum_{m>=1} (-1)^m/m! zeta_D(-m) t^m
    sub("1c. Exact identity (3.8) check at t=0.1,1.7,5.0")
    for p in [2,3,5]:
        for tt in [mp.mpf('0.1'),mp.mpf('1.7'),mp.mpf('5.0')]:
            x=mp.log(tt)/mp.log(p)
            ser=sum((-1)**m/mp.factorial(m)*zetaD(-m,p,2)*tt**m for m in range(1,80))
            lhs=H_infinite(tt,p,2)
            rhs=tt**(-mp.mpf(1)/2)*profile(x,p,2).real+ser
            print("p=%d t=%s: H=%s RHS=%s residual=%s"%(p,mp.nstr(tt,3),mp.nstr(lhs,20),mp.nstr(rhs,20),mp.nstr(lhs-rhs,5)))

# ---------------------------------------------------------------------------
# 2. Certified extrema of the periodic profile P
# ---------------------------------------------------------------------------
def profile_coeffs(p, alpha=2, K=80):
    R = (1 - mp.mpf(1)/p)/(alpha*mp.log(p))
    s0 = mp.mpf(1)/alpha
    y = 2*mp.pi/(alpha*mp.log(p))
    cs = []
    for k in range(K+1):
        sk = mp.mpc(s0, k*y)
        cs.append(complex(R*mp.gamma(sk)))
    return cs, float(y), R

def profile(x, p, alpha=2, K=80):
    """P(x)=R sum_{k in Z} Gamma(s_k) exp(-2pi i k x/alpha), x real."""
    cs, y, R = profile_coeffs(p,alpha,K)
    # use mpmath for a single x (high precision)
    Rm = (1 - mp.mpf(1)/p)/(alpha*mp.log(p))
    s0 = mp.mpf(1)/alpha
    yy = 2*mp.pi/(alpha*mp.log(p))
    tot = mp.mpc(0)
    for k in range(-K,K+1):
        tot += mp.gamma(mp.mpc(s0,k*yy))*mp.e**(-2j*mp.pi*k*x/alpha)
    return Rm*tot

def profile_tail_bound(p, alpha=2, K=80):
    R = (1 - mp.mpf(1)/p)/(alpha*mp.log(p))
    y = 2*mp.pi/(alpha*mp.log(p))
    q = mp.e**(-mp.pi*y/2)
    # |Gamma(1/2+iy)|=sqrt(pi/cosh(pi y)) <= sqrt(2pi) e^{-pi|y|/2}
    return 2*R*mp.sqrt(2*mp.pi)*q**(K+1)/(1-q)

def profile_deriv_bound(p, alpha=2, K=80):
    R = (1 - mp.mpf(1)/p)/(alpha*mp.log(p))
    y = 2*mp.pi/(alpha*mp.log(p))
    q = mp.e**(-mp.pi*y/2)
    return R*mp.sqrt(2*mp.pi)*(2*mp.pi/alpha)*(2*q/(1-q)**2) + 20*profile_tail_bound(p,alpha,K)

def profile_extrema(p, alpha=2, K=80, grid=20001):
    cs, y, R = profile_coeffs(p,alpha,K)
    # P(x) = c0 + 2 Re sum_{k>=1} c_k e^{-2pi i k x/alpha}
    xs = alpha*(mp.mpf(0) + mp.mpf(0))  # unused
    import numpy as np
    xs = alpha*np.arange(grid)/grid
    vals = np.full(grid, cs[0].real)
    for k in range(1,K+1):
        c = cs[k]
        vals += 2*(c.real*np.cos(2*np.pi*k*xs/alpha) + c.imag*np.sin(2*np.pi*k*xs/alpha))
    mx = float(vals.max()); mn = float(vals.min())
    tb = profile_tail_bound(p,alpha,K)
    db = profile_deriv_bound(p,alpha,K)
    h = mp.mpf(alpha)/grid
    margin = mp.mpf(db)*h/2 + tb + mp.mpf('1e-12')*(1+K)
    return mn, mx, (mn-margin, mn+margin), (mx-margin, mx+margin), tb, db

def section_profile():
    hdr("2. CERTIFIED EXTREMA OF THE LOG-PERIODIC HEAT PROFILE P(x)")
    print("P(x) = R sum_{k in Z} Gamma((1+2pi i k/log p)/alpha) exp(-2pi i k x/alpha)")
    print("t^{1/alpha} H(t) - P(log_p t) -> 0 as t -> 0; P is alpha-periodic, positive, nonconstant.")
    print("Bounds use grid 20001 + analytic tail bound + analytic Lipschitz bound.\n")
    for alpha in [2,1]:
        for p in [2,3,5,7,11]:
            mn,mx,lo,hi,tb,db = profile_extrema(p,alpha,K=80,grid=20001)
            mean = (1-1/mp.mpf(p))/(alpha*mp.log(p))*mp.gamma(mp.mpf(1)/alpha)
            print("p=%2d alpha=%d:  min in [%.9f, %.9f]  max in [%.9f, %.9f]  mean=%.9f  max/min=%.6f" % (
                p,alpha,lo[0],lo[1],hi[0],hi[1],float(mean),hi[1]/lo[0]))
            print("             tail_bound=%s  Lipschitz_bound=%s" % (mp.nstr(tb,4), mp.nstr(db,5)))
        print()

def section_weyl():
    hdr("3. WEYL LAW AND ITS LOG-PERIODIC OSCILLATION")
    print("N(La)=#{xi in Q_p/Z_p : |xi|_p^alpha <= La} = p^{floor(log_p(La)/alpha)} for La>=1 (and 1 for La<1).")
    print("Hence N(La)/La^{1/alpha} = p^{floor(x)-x}, x=log_p(La)/alpha, whose accumulation set is [1/p,1].\n")
    for p in [2,3,5]:
        alpha=2
        vals=[]
        for k in range(1,7):
            for eps in [mp.mpf(0), mp.mpf('0.5'), mp.mpf('1')-mp.mpf('1e-6')]:
                x = k+eps
                La = mp.power(p, alpha*x)
                N = p**k if eps < 1 else p**k  # floor(k+eps)=k for eps<1
                ratio = mp.mpf(N)/mp.power(La, mp.mpf(1)/alpha)
                vals.append(float(ratio))
        print("p=%d: sample ratios near x=k and x=k+1^-: min=%.9f max=%.9f  predicted [1/p,1]=[%.6f,1]" % (
            p, min(vals), max(vals), 1/p))
    print("\nExact finite-level counting: N_n(La)=p^{min(n,floor(log_p(La)/alpha))} (La>=1), 1 (La<1).")
    print("No constant Weyl coefficient exists: limsup=1, liminf=1/p.")

# ---------------------------------------------------------------------------
# 3. Ball Vladimirov operator zeta
# ---------------------------------------------------------------------------
def zetaB_cont(s, p, alpha=2, M=500):
    """Meromorphic continuation zeta_B(s)=sum_{k>=0} binom(s+k-1,k) zeta_D(s+k)."""
    tot = mp.mpc(0)
    for k in range(M):
        tot += mp.binomial(s+k-1,k)*zetaD(s+k,p,alpha)
    return tot

def section_ball():
    hdr("4. BALL VLADIMIROV OPERATOR B^alpha (D^alpha = B^alpha + I - P_0)")
    print("P_0 = projection onto constants. D^alpha = B^alpha + I - P_0, i.e. B^alpha = D^alpha - (I-P_0).")
    print("B^alpha f(x)=p^alpha/Gamma_p(-alpha) int_{Z_p}(f(x)-f(y))|x-y|^{-1-alpha}dy,")
    print("Gamma_p(-alpha)=(1-p^{-1})/(1-p^{-alpha}); eigenvalues p^{alpha n}-1 (mult phi(p^n)), 0 (mult 1).")
    print("zeta_B(s)=sum_{n>=1} phi(p^n)(p^{alpha n}-1)^{-s}")
    print("         =sum_{k>=0} binom(s+k-1,k) zeta_D(s+k)  (meromorphic continuation).\n")
    for p in [2,3,5]:
        print("p=%d"%p)
        # compare continuation with direct sum in convergence region
        for s in [mp.mpf('2.5'), mp.mpf('1.3')]:
            direct = sum(phi(p,n)*mp.power(mp.mpf(p)**(2*n)-1,-s) for n in range(1,500))
            cont = zetaB_cont(s,p,2,M=400)
            print("  s=%s direct=%.15g continuation=%.15g diff=%.2e" % (mp.nstr(s,4),float(direct.real),float(cont.real),abs(float((direct-cont).real))))
        R = (1-1/mp.mpf(p))/(2*mp.log(p))
        eps = mp.mpf('1e-7')
        for m0 in range(0,4):
            s0 = mp.mpf('0.5')-m0
            pred = R*mp.binomial(mp.mpf('-0.5'),m0)
            val = zetaB_cont(s0+eps,p,2,M=500)
            print("  pole s=%.1f: eps*zetaB=%s  predicted residue=%s" % (s0, mp.nstr(eps*val,14), mp.nstr(pred,14)))
        # zeta_B(0), derivative
        zB0 = zetaD(0,p,2)
        zp = -2*mp.log(p)/(p-1) + sum(zetaD(m,p,2)/m for m in range(1,2000))
        # tail bound for sum_{m>M} zeta_D(m)/m <= (p-1) sum p^{-2m}/(m(p^2?)) ~ simple bound
        M=2000
        tail = 2*(p-1)*mp.mpf(p)**(-2*(M+1))/(M+1)/(1-mp.mpf(p)**(-2))
        print("  zeta_B(0)=%s (exact -1);  zeta_B'(0) in [%s, %s]" % (
            mp.nstr(zB0,10), mp.nstr(zp-tail,18), mp.nstr(zp+tail,18)))
        print("  det_zeta B = exp(-zeta_B'(0)) in [%s, %s]" % (
            mp.nstr(mp.e**(-(zp+tail)),16), mp.nstr(mp.e**(-(zp-tail)),16)))
        print()

# ---------------------------------------------------------------------------
# 4. Finite-level zeta zeros and exact rational identities
# ---------------------------------------------------------------------------
def section_zeta_zeros():
    hdr("5. FINITE-LEVEL ZETA ZEROS AND VALUES")
    print("zeta_n(s)=(1-p^{-1}) X(1-X^n)/(1-X), X=p^{1-alpha s}.")
    print("Zeros: X=e^{2pi i m/n}, m=1..n-1, i.e. s=(1-(2pi i/log p)(k+m/n))/alpha; all on Re s=1/alpha.")
    print("At s=(1+2pi i k/log p)/alpha: zeta_n=(1-p^{-1}) n -> infinity.\n")
    for p in [2,3,5]:
        alpha=2
        n=4
        # check zeros exactly/numerically
        for m in [1,2,3]:
            s = (1 - 2j*mp.pi*(mp.mpf(0)+mp.mpf(m)/n)/mp.log(p))/alpha
            val = zetaD_finite(s,p,n,alpha)
            print("p=%d n=%d zero m=%d: |zeta_n(s)|=%.3e" % (p,n,m,abs(val)))
        # boundary boundedness away from poles
        s = mp.mpf('0.5') + 1j*mp.mpf('0.37')
        print("  boundary sample s=0.5+0.37i, n=4: |zeta_n|=%s" % mp.nstr(abs(zetaD_finite(s,p,n,alpha)),10))
        # pole growth
        s = mp.mpf('0.5')
        print("  at s=1/2: zeta_n=%s (=(1-1/p)n=%s)" % (mp.nstr(zetaD_finite(s,p,n,alpha),10), (1-1/mp.mpf(p))*n))
        # integer values and p-adic valuations at ell=p
        for m in [1,2,3]:
            v = zetaD(-m,p,alpha)
            print("  zeta_D(-%d)=%s" % (m, mp.nstr(v,20)))
        print("  det_zeta D^alpha = p^{alpha/(p-1)} = %s;  Casimir zeta_D(-1/2) = %s" % (
            mp.nstr(mp.power(p, mp.mpf(2)/(p-1)),20), mp.nstr(zetaD(-mp.mpf('0.5'),p,alpha),20)))
        print()

# ---------------------------------------------------------------------------
# 5. Cycle Laplacian and Ihara/edge zeta Newton polygons
# ---------------------------------------------------------------------------
def vp_int(n,p):
    if n==0: return None
    v=0; n=abs(int(n))
    while n%p==0:
        n//=p; v+=1
    return v

def newton_slopes_exact(coeffs, p):
    pts=[]
    for i,c in enumerate(coeffs):
        if c==0: continue
        pts.append((i, vp_int(c,p)))
    hull=[]
    for pt in pts:
        while len(hull)>=2:
            (x1,y1),(x2,y2)=hull[-2],hull[-1]
            if (x2-x1)*(pt[1]-y1)-(y2-y1)*(pt[0]-x1) <= 0:
                hull.pop()
            else:
                break
        hull.append(pt)
    slopes=[(sp.Rational(b[1]-a[1], b[0]-a[0]), b[0]-a[0]) for a,b in zip(hull,hull[1:])]
    return hull, slopes

def charpoly_cycle(N):
    T=sp.symbols('T')
    x=(2-T)/2
    TN=sp.chebyshevt(N,x)
    chi = 2-2*TN if N%2==1 else 2*TN-2
    return sp.Poly(sp.expand(chi),T,domain=sp.ZZ)

def section_ihara_newton():
    hdr("6. CYCLE LAPLACIAN, IHARA/EDGE ZETA, AND THEIR NEWTON POLYGONS")
    print("Cycle C_N: Ihara zeta Z(u)=(1-u^N)^{-2}; Hashimoto edge matrix B has")
    print("det(I-uB)=(1-u^N)^2, so the unweighted edge zeta equals the Ihara zeta.")
    print("Spanning trees tau(C_N)=N, product of nonzero Laplacian eigenvalues = N^2.")
    print("chi_N(T)=det(T-Delta_N)=(-1)^{N-1}(2-a^N-a^{-N}) with a+a^{-1}=2-T.")
    print("Root valuations of chi_N(T)/T: 2/phi(p^m), multiplicity phi(p^m), m=1..n.\n")
    for p,nmax in [(2,5),(3,4),(5,3),(7,2)]:
        for n in range(1,nmax+1):
            N=p**n
            chi=charpoly_cycle(N)
            coeffs=[int(c) for c in chi.all_coeffs()[::-1]]  # low->high
            Q=coeffs[1:]
            hull,slopes=newton_slopes_exact(Q,p)
            got={}
            for s,l in slopes: got[-s]=got.get(-s,0)+l
            pred={}
            for m in range(1,n+1):
                pred[sp.Rational(2,p**(m-1)*(p-1))]=pred.get(sp.Rational(2,p**(m-1)*(p-1)),0)+phi(p,m)
            print("p=%d n=%d N=%d  match=%s  Q(0)=%d  v_p(Q(0))=%d  roots=%s" % (
                p,n,N,got==pred,int(Q[0]),vp_int(Q[0],p),
                sorted([(str(k),v) for k,v in got.items()], key=lambda z:-sp.Rational(z[0]))))
    print()
    sub("Shifted Ihara numerator (1+v)^{M}-1  (edge zeta equals its square)")
    print("For M=p^A M_0 (p not | M_0): slopes -1/phi(p^a) mult phi(p^a), a=1..A,")
    print("and slope 0 with multiplicity M-p^A (plus the root v=0 corresponding to zeta=1).")
    print("For the squared polynomial (1-u^M)^2, all finite multiplicities double.")
    for p,nmax in [(2,4),(3,3),(5,2),(7,2)]:
        for n in range(1,nmax+1):
            M=p**n
            coeffs=[math.comb(M,k) for k in range(M+1)]
            coeffs[0]-=1
            hull,slopes=newton_slopes_exact(coeffs,p)
            got={}
            for s,l in slopes: got[-s]=got.get(-s,0)+l
            A=vp_int(M,p); pA=p**A
            pred={}
            for a in range(1,A+1):
                pred[sp.Rational(1,p**(a-1)*(p-1))]=pred.get(sp.Rational(1,p**(a-1)*(p-1)),0)+phi(p,a)
            if M-pA>0:
                pred[sp.Integer(0)]=pred.get(sp.Integer(0),0)+(M-pA)
            print("p=%d n=%d M=%d  match=%s  slopes(-root vals)=%s" % (
                p,n,M,got==pred,
                sorted([(str(k),v) for k,v in got.items()], key=lambda z:-sp.Rational(z[0]))))
    # coefficient expansion of Ihara zeta
    print("\nIhara zeta coefficients: (1-u^N)^{-2}=sum_{k>=0}(k+1)u^{Nk}; first few nonzero at multiples of N.")
    N=5
    print("  N=5: coeffs at 0,5,10,15 =", [ (1 if k==0 else (k//N+1 if k%N==0 else 0)) for k in [0,5,10,15]])

# ---------------------------------------------------------------------------
# 6. p-adic interpolation of zeta_D
# ---------------------------------------------------------------------------
def v_ell(x, ell):
    if x == 0: return None
    v=0; x=abs(x)
    while x%ell==0:
        x//=ell; v+=1
    return v

def v_frac(fr, ell):
    if fr == 0: return None
    return v_ell(fr.numerator,ell)-v_ell(fr.denominator,ell)

def log_unit(p, ell, P):
    """L = log_ell(<p>) mod ell^P, as an integer in [0, ell^P)."""
    mod=ell**P
    if ell==2:
        # Teich mu_2={+-1}; <p> = p if p=1 mod4 else -p
        if p%4==1:
            u=(p-1)%mod
        else:
            u=(-p-1)%mod
        L=0
        n=0
        while True:
            n+=1
            vn=v_ell(n,2); odd=n>>vn
            # u^n has v2 >= 2n >= vn; compute modulo 2^{P+vn} exactly
            mod2=1<<(P+vn)
            ue=pow(u,n,mod2)
            assert ue % (1<<vn)==0
            un=ue>>vn
            term=(un*pow(odd,-1,mod))%mod
            if n%2==0: term=(-term)%mod
            L=(L+term)%mod
            if n*2 - 14 >= P: break
            if n>4*P+80: break
        return L
    else:
        w=p%mod
        for _ in range(P+5):
            w=pow(w,ell,mod)
        w_inv=pow(w,-1,mod)
        pp=(p*w_inv)%mod
        u=(pp-1)%mod
        vu=v_ell(u,ell) if u!=0 else P
        L=0; n=0
        while True:
            n+=1
            vn=v_ell(n,ell); odd=n//(ell**vn)
            mod2=ell**(P+vn)
            ue=pow(u,n,mod2)
            assert ue % (ell**vn)==0
            un=ue//(ell**vn)
            term=(un*pow(odd,-1,mod))%mod
            if n%2==0: term=(-term)%mod
            L=(L+term)%mod
            if n*vu - 14 >= P: break
            if n>6*P+80: break
        return L

_euler_cache={}
def eulerian_coeffs(n):
    if n in _euler_cache: return _euler_cache[n]
    if n==0: return [1]
    A=[1]
    for m in range(2,n+1):
        B=[0]*m
        for k in range(m):
            val=0
            if k<len(A): val += (k+1)*A[k]
            if k-1>=0: val += (m-k)*A[k-1]
            B[k]=val
        A=B
    _euler_cache[n]=A
    return A

def eval_poly(coeffs,x):
    res=Fraction(0)
    for c in reversed(coeffs):
        res=res*x+c
    return res

def interp_coeff_vals(ell,p,alpha,r,N,P):
    m = ell-1 if ell!=2 else 2
    L = log_unit(p,ell,P)
    # check L precision: compare with P+25
    L2 = log_unit(p,ell,P+25)
    assert (L2 - L) % (ell**P) == 0, "log precision failure"
    B = Fraction(p)**(1-alpha*r)
    pref = Fraction(p-1)*Fraction(p)**(-alpha*r)
    c = Fraction(alpha*m*L)
    vals=[]
    for n in range(N+1):
        An = eval_poly(eulerian_coeffs(n),B) if n>0 else Fraction(1)
        a = pref*((-c)**n)*An/((1-B)**(n+1)*Fraction(math.factorial(n)))
        vals.append(v_frac(a,ell))
    return vals, v_frac(B-1,ell) if B!=1 else None, v_frac(c,ell)

def lower_hull_from_vals(vals):
    pts=[(n,v) for n,v in enumerate(vals) if v is not None]
    hull=[]
    for pt in pts:
        while len(hull)>=2:
            (x1,y1),(x2,y2)=hull[-2],hull[-1]
            if (x2-x1)*(pt[1]-y1)-(y2-y1)*(pt[0]-x1)<=0:
                hull.pop()
            else:
                break
        hull.append(pt)
    slopes=[(Fraction(b[1]-a[1], b[0]-a[0]), b[0]-a[0]) for a,b in zip(hull,hull[1:])]
    return hull,slopes

def section_interp():
    hdr("7. p-ADIC INTERPOLATION OF zeta_D AND NEWTON POLYGONS")
    print("ell != p, m_ell=ell-1 (ell odd), m_2=2, s=r+m_ell t.")
    print("F(t)=zeta_D(r+m_ell t)=C/(e^{ct}-B), C=(p-1)p^{-alpha r}, B=p^{1-alpha r}, c=alpha m_ell L_p,")
    print("L_p=log_ell<p>.  Taylor coefficients:")
    print("a_n = C (-c)^n A_n(B) / ((1-B)^{n+1} n!),  A_n Eulerian polynomial (A_0=1).")
    print("If delta=v_ell(1-B)=0 (ell odd), the first Newton slope is sigma=v_ell(c)-1/(ell-1),")
    print("and v_ell(a_{ell^k})-v_ell(a_0)=ell^k sigma + 1/(ell-1) exactly.\n")
    cases=[
        (3,2,2,0),(3,2,2,1),(3,2,2,2),
        (5,2,2,0),(5,2,2,1),(5,2,2,2),(5,2,2,3),
        (5,3,2,0),(7,3,2,0),(7,2,2,0),
        (7,2,2,2),(5,11,2,0),(5,11,2,3),(3,7,2,0),(3,7,2,2),
        (2,3,2,0),(2,3,2,1),(2,3,2,2),
        (2,5,2,0),(2,5,2,1),(2,5,2,2),
        (2,7,2,0),(2,7,2,1),
        (2,3,1,0),(2,3,1,2),(2,5,1,0),(2,7,1,0),
        (3,2,1,0),(5,2,1,0),(7,3,1,0),
    ]
    for (ell,p,alpha,r) in cases:
        if alpha*r==1:
            print("ell=%d p=%d alpha=%d r=%d: B=1 -> pole at t=0 (s=1/alpha), no Taylor series\n"%(ell,p,alpha,r))
            continue
        N=20; P=170
        vals,delta,gamma = interp_coeff_vals(ell,p,alpha,r,N,P)
        # stability check with P+20
        vals2,_,_ = interp_coeff_vals(ell,p,alpha,r,N,P+20)
        stable = (vals==vals2)
        hull,slopes=lower_hull_from_vals(vals)
        first=slopes[0][0] if slopes else None
        m = ell-1 if ell!=2 else 2
        sigma=Fraction(gamma) - (Fraction(1,ell-1) if ell>2 else 1)
        print("ell=%d p=%d alpha=%d r=%d | delta=%s gamma=%s | sigma=%s | finite first slope=%s | stable=%s"%(
            ell,p,alpha,r,delta,gamma,sigma,first,stable))
        print("   v(a_n), n=0..12:", vals[:13])
        print("   hull first segments:", [(a,b) for a,b in hull[:5]], " slopes:", [(str(s),l) for s,l in slopes[:5]])
        if delta==0:
            # exact identity along n=ell^k
            for k in range(1,4):
                n=ell**k
                if n<=N:
                    lhs=vals[n]-vals[0]
                    rhs=Fraction(n)*sigma + Fraction(1,ell-1)
                    print("   check n=ell^%d=%d: v(a_n)-v(a_0)=%s  predicted=%s  match=%s"%(k,n,lhs,rhs,lhs==rhs))
        print()

# ---------------------------------------------------------------------------
# 7. Profinite Ihara zeta limit
# ---------------------------------------------------------------------------
def section_profinite_ihara():
    hdr("8. PROFINITE LIMIT OF THE IHARA ZETA OF C_{p^n}")
    print("Z_n(u)=(1-u^{p^n})^{-2}.  As n->infinity:")
    print("  |u|_p<1: u^{p^n}->0, so Z_n(u)->1.")
    print("  p odd, u in Z_p^x: u^{p^n}->omega(u) (Teichmuller lift), so Z_n(u)->(1-omega(u))^{-2}")
    print("     if omega(u)!=1, and |Z_n(u)|_p -> infinity if omega(u)=1.")
    print("  p=2, u in Z_2^x: u^{2^n}->1, so |Z_n(u)|_2 -> infinity for every unit u.\n")
    for p in [3,5]:
        M=40
        mod=p**M
        for u in [2, p+1, p+2]:
            if u%p==0: continue
            # Teich lift omega = lim u^{p^k} mod p^M
            w=u%mod
            for _ in range(M+5):
                w=pow(w,p,mod)
            # compute Z_n(u) for n=1..8 via numerator 1-u^{p^n} mod p^M
            print("p=%d u=%d: omega(u) mod p^M = %d (omega^? check omega^{p-1}=%d mod p)"%(
                p,u,w, pow(w,p-1,p)))
            for n in [1,2,3,5,8]:
                un=pow(u,p**n,mod)
                diff=(1-un)%mod
                v=vp_int(diff,p) if diff!=0 else M
                print("   n=%d: 1-u^{p^n} has v_p=%s (mod p^%d); Z_n valuation = %s"%(
                    n, v if v<M else ">=%d"%M, M, -2*v if v<M else "<=-%d"%(2*M)))
            print()
    # p=2 example
    p=2; M=40; mod=2**M
    for u in [3,5,7]:
        ws=[]
        for n in [1,2,3,5,8]:
            un=pow(u,2**n,mod)
            diff=(1-un)%mod
            v=vp_int(diff,2) if diff!=0 else M
            ws.append((n,v))
        print("p=2 u=%d: v_2(1-u^{2^n}) for n=1,2,3,5,8: %s -> grows, so Z_n diverges"%(u,ws))
    print()

# ---------------------------------------------------------------------------
# 8. Eulerian coefficient identity symbolic check
# ---------------------------------------------------------------------------
def section_eulerian_check():
    hdr("9. EULERIAN GENERATING FUNCTION CHECK")
    t,x=sp.symbols('t x')
    # A_n(t) from recurrence == coefficient of (1-t)/(e^{x(t-1)}-t)
    ser=sp.series((1-t)/(sp.exp(x*(t-1))-t),x,0,8).removeO()
    for n in range(0,8):
        coeff=sp.expand(sp.simplify(ser.coeff(x,n)*sp.factorial(n)))
        An=sum(c*t**k for k,c in enumerate(eulerian_coeffs(n)))
        print("n=%d  n![x^n] generating = %s   A_n(t) = %s   match=%s"%(n,coeff,sp.expand(An),sp.expand(coeff-An)==0))
    print("Also A_{ell^k}(t) == (1-t)^{ell^k-1} mod ell checked for small (ell,k):")
    for ell in [2,3,5]:
        for k in [1,2]:
            n=ell**k
            An=[c%ell for c in eulerian_coeffs(n)]
            # reduce (1-t)^{n-1} mod ell
            P=[math.comb(n-1,j)*(-1)**j % ell for j in range(n)]
            print("  ell=%d k=%d n=%d  match=%s"%(ell,k,n,An==P))


def section_kernels():
    hdr("1d. EXPLICIT HEAT AND GREEN KERNELS ON Z_p")
    print("D^alpha eigenbasis chi_xi; kernel K_t(x,y)=K_t(x-y)=sum_xi exp(-t|xi|_p^alpha) chi_xi(x-y).")
    print("For x != 0, k=v_p(x): K_t(x) = 1 + sum_{m=1}^k phi(p^m)e^{-t p^{alpha m}} - p^k e^{-t p^{alpha(k+1)}}.")
    print("K_t(0)=H(t)=1+sum_{m>=1} phi(p^m)e^{-t p^{alpha m}}.")
    print("Green kernel (alpha>1, on mean-zero functions): G(0)=sum_{m>=1} phi(p^m)p^{-alpha m},")
    print("G(x)=sum_{m=1}^k phi(p^m)p^{-alpha m} - p^{k(1-alpha)-alpha} for v_p(x)=k>=0.")
    print("For alpha=2: G(0)=1/p, G(x)=p^{-1}-p^{-k-1}-p^{-k-2} (k=v_p(x)>=0), integral over Z_p =0.\n")
    for (p,n,alpha) in [(2,3,2),(3,2,2)]:
        N=p**n
        # characters k=0..N-1, xi=k/N, |xi|_p = N/|k|_p? |k/N|_p = p^{n-v_p(k)}
        t=mp.mpf('0.7')
        print("p=%d n=%d N=%d, t=%.1f: direct character sum vs shell formula"%(p,n,N,float(t)))
        for x in range(min(N,8)):
            # direct K_t(x)=sum_{k=0}^{N-1} exp(-t |k/N|_p^alpha) e^{2pi i k x/N}
            val=mp.mpc(0)
            for k in range(N):
                if k==0:
                    lam=mp.mpf(0)
                else:
                    vk=vp_int(k,p)
                    lam=mp.mpf(p)**(alpha*(n-vk))
                val += mp.e**(-t*lam)*mp.e**(2j*mp.pi*k*x/N)
            # shell formula
            if x==0:
                form=H_finite(t,p,n,alpha)
            else:
                # v_p(x) considering x as integer 0..N-1
                k=vp_int(x,p)
                form=mp.mpf(1)+sum(phi(p,m)*mp.e**(-t*mp.mpf(p)**(alpha*m)) for m in range(1,k+1)) - mp.mpf(p)**k*mp.e**(-t*mp.mpf(p)**(alpha*(k+1)))
            print("   x=%d: direct=%.12f  formula=%.12f  diff=%.2e"%(x,val.real,float(form),abs(val.real-form)))
        # Green function check for alpha=2
        alpha=2
        G0=sum(phi(p,m)*mp.mpf(p)**(-alpha*m) for m in range(1,200))
        print("   Green G(0)=%s  (predicted 1/p=%s)"%(mp.nstr(G0,12),mp.nstr(mp.mpf(1)/p,12)))
        # direct finite spectral sum for G(x), x!=0
        for x in range(1,min(N,6)):
            k=vp_int(x,p)
            Gn=mp.mpc(0)
            for kk in range(N):
                if kk==0: continue
                vk=vp_int(kk,p); lam=mp.mpf(p)**(alpha*(n-vk))
                Gn += (1/lam)*mp.e**(2j*mp.pi*kk*x/N)
            form=sum(phi(p,m)*mp.mpf(p)**(-alpha*m) for m in range(1,k+1)) - mp.mpf(p)**(k*(1-alpha)-alpha)
            print("   G(x=%d, k=%d): direct=%.12f formula=%.12f diff=%.2e"%(x,k,Gn.real,float(form),abs(Gn.real-form)))
        print()

def main():
    section_heat_zeta()
    section_kernels()
    section_profile()
    section_weyl()
    section_ball()
    section_zeta_zeros()
    section_ihara_newton()
    section_interp()
    section_profinite_ihara()
    section_eulerian_check()
    print("\n"+LINE); print("END OF CERTIFIED OUTPUT"); print(LINE)

if __name__=="__main__":
    main()
