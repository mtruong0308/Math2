"""
k1_normalisation.py -- normalisation dictionary for the cone-restricted
indefinite KK sums at quadratic irrationals, with exact symbolic checks.

Run:  python3 k1_normalisation.py
"""
import sympy as sp
import mpmath as mp
import numpy as np
import math, bisect
import cone_core as C

mp.mp.dps = 50
print("=" * 78)
print("1. Exact identity between the model form and the norm form (sympy)")
print("=" * 78)
p, q, r, rp = sp.symbols('p q r rp')
Qnorm = sp.expand((p - r*q)*(p - rp*q))
qmod = sp.expand(p**2 - r**2*q**2)
rhs = sp.expand((2*r/(r - rp))*Qnorm - ((r + rp)/(r - rp))*(p - r*q)**2)
print("Q(p,q)   =", Qnorm)
print("q_mod    =", qmod)
print("check q_mod - [(2r/(r-r'))Q - ((r+r')/(r-r'))(p-rq)^2] =",
      sp.simplify(qmod - rhs))
assert sp.simplify(qmod - rhs) == 0
print("=> exact identity holds identically (not just asymptotically).")
print("Corollary: on an orbit (p_k,q_k)=M^k d, with u_k=p_k-r q_k=eps^{-k} x,")
print("  Q(p_k,q_k)=m_O is CONSTANT, and")
print("  q_mod(p_k,q_k) = (2r/(r-r')) m_O - ((r+r')/(r-r')) eps^{-2k} x^2.")
print("  For r'=-r (r=sqrt D) the correction vanishes: q_mod = Q exactly.")
print()

print("=" * 78)
print("2. Orbit law and fundamental-domain checks for five quadratic ratios")
print("=" * 78)
cases = [
    ("phi",       1, -1, 1, 1),
    ("sqrt2",     0, -2, 3, 2),
    ("sqrt3",     0, -3, 2, 1),
    ("1+sqrt2",   2, -1, 1, 2),
    ("phi^2",     3,  1, 0, 1),
]
for name, T, N, d, c in cases:
    Delta = T*T - 4*N
    rr = (mp.mpf(T) + mp.sqrt(Delta)) / 2
    rr2 = (mp.mpf(T) - mp.sqrt(Delta)) / 2
    eps = d + c*rr
    # check norm 1
    assert abs((d + c*rr)*(d + c*rr2) - 1) < mp.mpf('1e-30')
    us, vs = d + c*T, c
    M = [[us, -c*N], [c, d]]
    assert M[0][0]*M[1][1] - M[0][1]*M[1][0] == 1
    # pick several chamber points and orbit them; check formulas
    ok = True
    for (p0, q0) in [(us, vs), (us+1, vs), (2*us+1, 2*vs), (3*us+2, 3*vs+1)]:
        x = mp.mpf(p0) - rr*q0
        if x <= 0:   # ensure in chamber
            continue
        mO = mp.mpf(p0)**2 - T*p0*q0 + N*q0**2
        pk, qk = mp.mpf(p0), mp.mpf(q0)
        for k in range(0, 6):
            uk = mp.mpf(p0)*eps**(-k) - rr*mp.mpf(q0)*eps**(-k)  # placeholder
            uk = eps**(-k)*x
            vk = eps**k*(mp.mpf(p0) - rr2*q0)
            qk2 = (vk - uk)/(rr - rr2)
            pk2 = (rr*vk - rr2*uk)/(rr - rr2)
            qmk = (2*rr/(rr-rr2))*mO - ((rr+rr2)/(rr-rr2))*eps**(-2*k)*x*x
            if abs(pk2**2 - rr**2*qk2**2 - qmk) > mp.mpf('1e-20'):
                ok = False
            if abs((pk2 - rr*qk2)*(pk2 - rr2*qk2) - mO) > mp.mpf('1e-20'):
                ok = False
            # compare with integer orbit M^k (rounded)
            if abs(pk - pk2) > mp.mpf('1e-20') or abs(qk - qk2) > mp.mpf('1e-20'):
                ok = False
            pk, qk = M[0][0]*pk + M[0][1]*qk, M[1][0]*pk + M[1][1]*qk
    print(f"  r={name:8s} T={T:2d} N={N:2d} r={mp.nstr(rr,12):>15} r'={mp.nstr(rr2,12):>15} "
          f"eps={mp.nstr(eps,12):>14} u/v={us}/{vs}  orbit law OK={ok}")
print()

print("=" * 78)
print("3. The normalisation dictionary at r = phi (exact and numerical)")
print("=" * 78)
phi, s5, lphi = C.PHI, C.SQ5, C.LOGPHI
amp, ZL, W, aeta, bare = C.AMP_PHI, C.ZETA3L5, C.W_PHI, C.AETA_PHI, C.BARE_PHI
print(f"  (2 phi/sqrt5)^(-3) = 5 sqrt5/(8 phi^3)      = {mp.nstr(amp,25)}")
print(f"  zeta(3) L(3,chi_5)                          = {mp.nstr(ZL,25)}")
print(f"  Sigma_* = amp * zeta(3) L(3,chi_5)          = {mp.nstr(W,25)}")
print(f"  a_eta(phi) = Sigma_*/log(phi)               = {mp.nstr(aeta,25)}")
print(f"  4 a_eta(phi)                                = {mp.nstr(4*aeta,25)}")
print(f"  5 sqrt5/(2 phi^3 log phi) = 4 amp/log(phi)  = {mp.nstr(bare,25)}")
print(f"  4 a_eta / [5sqrt5/(2phi^3 logphi)]          = 4/zl = {mp.nstr(4*aeta/bare,20)}")
print(f"  zeta(3)L(3,chi_5) = 4a_eta / (4amp/logphi)  = {mp.nstr(ZL,20)}")
print(f"  check bare * zeta(3)L(3,chi_5) - 4 a_eta    = {mp.nstr(bare*ZL-4*aeta,5)}")
print(f"  difference 4a_eta - bare                    = {mp.nstr(4*aeta-bare,20)}")
print(f"  difference / bare = zeta(3)L - 1            = {mp.nstr(ZL-1,20)}")
print("  RESOLUTION: 5sqrt5/(2phi^3 logphi) = 4(2phi/sqrt5)^(-3)/logphi = 4 a_eta / [zeta(3)L(3,chi5)]")
print("  is the GEOMETRIC single-orbit-per-sector coefficient (four sectors, weight (2phi/sqrt5)^(-3),")
print("  density 1/logphi per sector). It is NOT the coefficient of the cone sum (a_eta) nor of the")
print("  full-lattice magnitude box sum (4 a_eta = 2.8179152177...); the deficit is exactly the")
print("  arithmetic orbit sum zeta(3)L(3,chi5) = 1.0275480117... .")
print()
print("  Sum                                 rapidity/cutoff variable   exact coefficient")
print("  -------------------------------------------------------------------------------------")
print("  one-sign rapidity sum Phi_one(T)    T (eta_max)                a_eta/2 = 0.3522394022132...")
print("  chamber rapidity sum (both signs)   T=eta_max                  a_eta   = 0.7044788044263...")
print("  cone sum S(k)                       T=artanh(phi/k)            a_eta   (plus zeta(6))")
print("  cone sum in delta=k-phi             log(1/(k-phi))             a_eta/2")
print("  magnitude box, one chamber          log Lambda                 a_eta")
print("  magnitude box, full lattice         log Lambda                 4 a_eta = 2.8179152177054...")
print("  norm-form full box                  log Lambda                 (4a_eta/amp) = 8.5413364...")
print("  single primitive orbit x 4 sectors  log Lambda                 4 amp/logphi = 2.7423684202640...")
print("  (the last line omits the arithmetic orbit factor zeta(3)L(3,chi_5)=1.0275480117417...)")
print()
print("  ratios:")
print(f"    [single-orbit 4amp/logphi] / a_eta = 4/zl = {mp.nstr(4/ZL,20)}")
print(f"    [full-lattice 4a_eta] / [single-orbit]     = zl   = {mp.nstr(ZL,20)}")
print(f"    [full-lattice 4a_eta] / a_eta              = 4")
print()

# Independent numeric check of the box coefficient by exact orbit enumeration.
print("=" * 78)
print("4. Box sums from the exact orbit formula (r=phi, p0<=600, eps=phi^2)")
print("=" * 78)
phif = float(phi)
P0 = 600
pts = []
epsf = phif**2
for p0 in range(2, P0+1):
    for q0 in range(1, p0//2 + 1):
        x = p0 - phif*q0
        v0 = p0 - (1-phif)*q0
        N0 = p0*p0 - p0*q0 - q0*q0
        for k in range(0, 80):
            pk = (phif*epsf**k*v0 - (1-phif)*epsf**(-k)*x)/(2*phif-1)
            if pk > 3e6: break
            qmk = (2*phif/(2*phif-1))*N0 - (1/(2*phif-1))*x*x*epsf**(-2*k)
            pts.append((pk, qmk**-3))
pts.sort()
xs = [t[0] for t in pts]; ws = [t[1] for t in pts]
cum = np.cumsum(ws)
def Bch(L):
    i = bisect.bisect_right(xs, L)
    return float(cum[i-1]) if i else 0.0
per = 2*math.log(phif)   # eps = phi^2 scales p by phi^2 -> period 2 log phi
for Lam in (1e2, 1e3, 1e4, 1e5):
    b1 = Bch(Lam); b2 = Bch(Lam*math.exp(3*per))
    print(f"  Lambda={Lam:8.0f}  B_ch^q>=1={b1:10.6f}   slope over 3 periods = "
          f"{(b2-b1)/(3*per):.9f}   (a_eta/2 = {float(aeta/2):.9f})")
print("  => one chamber (both signs n0) has slope 2*(a_eta/2)=a_eta;")
print("     full lattice (two chambers + two wedge halves, a_eta^-=a_eta at phi) = 4 a_eta.")
print()

print("=" * 78)
print("5. Staircase jump formula at r=phi: Delta S = 2 zeta(6)/(p^2-phi^2 q^2)^3")
print("=" * 78)
z6, z3 = C.ZETA6, C.ZETA3
for (pp, qq) in [(3,1),(2,1),(5,2),(5,3),(13,8),(34,21)]:
    q0 = mp.mpf(pp)**2 - phi**2*mp.mpf(qq)**2
    formula = 2*z6/q0**3
    # direct sum over the ray (n0,n4)=(± m qq, m pp), m>=1
    direct = 2*mp.nsum(lambda m: (mp.mpf(m)**2*q0)**-3, [1, mp.inf])
    print(f"  p/q={pp}/{qq}: 2 zeta(6)/q0^3 = {mp.nstr(formula,18)}  direct ray sum = "
          f"{mp.nstr(direct,18)}  diff = {mp.nstr(formula-direct,3)}")
print()
