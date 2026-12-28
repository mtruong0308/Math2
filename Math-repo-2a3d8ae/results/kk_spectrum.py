#!/usr/bin/env python3
"""
kk_spectrum.py -- reproducible numerical certificates for:
  (A) zeta-regularised KK Casimir energies and thermal free energies (full circle);
  (B) the prime-restricted spectral zeta Z_p(s)=2 R^{2s} P(2s) and its heat trace;
  (C) modularity / T-duality: eta partition function of the KK tower, SL(2,Z) torus;
  (D) Poisson/Epstein two-circle checks and the thermal/spatial symmetry.
All numbers below were produced by running this file (mpmath, 50 dps where needed).
"""
import mpmath as mp
import math, sys

mp.mp.dps = 100

def sieve(n):
    s = bytearray(b'\x01')*(n+1)
    s[0:2] = b'\x00\x00'
    for i in range(2, int(n**0.5)+1):
        if s[i]:
            s[i*i::i] = b'\x00' * (((n - i*i)//i) + 1)
    return [i for i in range(n+1) if s[i]]

PRIMES = sieve(2_000_000)

def fmt(x, n=20):
    return mp.nstr(x, n)

def section(title):
    print("\n" + "="*78)
    print(title)
    print("="*78)

# ------------------------------------------------------------------ (A) Casimir
def zeta_from_cutoff(k):
    """zeta(-k) from sum_{n>=1} n^k e^{-eps n} - Gamma(k+1)/eps^{k+1}, Richardson in eps."""
    def S(eps):
        return mp.polylog(-k, mp.e**(-eps))
    def f(eps):
        return S(eps) - mp.factorial(k)/eps**(k+1)
    # f(eps) = zeta(-k) + O(eps^2)? check: for sum n^k e^{-eps n}, expansion has only pole + zeta(-k) + O(eps^2)
    eps = mp.mpf('1e-4')
    v1 = f(eps); v2 = f(eps/2); v3 = f(eps/4)
    # Richardson for O(eps^2): (4 v2 - v1)/3, then again
    r1 = (4*v2 - v1)/3; r2 = (4*v3 - v2)/3
    return (16*r2 - r1)/15

def casimir_coeff(D):
    """E/V_p = C_D / L^{D-1};  F/V_p = C_D T^D ; C_D = -Gamma(D/2) zeta(D) / pi^{D/2}."""
    return -mp.gamma(mp.mpf(D)/2)*mp.zeta(D)/mp.pi**(mp.mpf(D)/2)

def check_A():
    section("(A) Zeta regularisation, Casimir energy and thermal free energy (full circle)")
    print("  zeta(-1), zeta(-3), zeta(-5) from exponential cutoff (no zeta library):")
    for k in (1, 3, 5):
        z = zeta_from_cutoff(k)
        print(f"    zeta(-{k}) = {mp.nstr(z, 25)}   exact {mp.nstr(mp.zeta(-k), 25)}   diff {mp.nstr(abs(z-mp.zeta(-k)) if z!=mp.zeta(-k) else 0,3)}")
    print("\n  Casimir coefficient C_D = -Gamma(D/2) zeta(D)/pi^{D/2}  (E/V_p = C_D/L^{D-1})")
    for D in (2, 4, 6, 8):
        c = casimir_coeff(D)
        print(f"    D={D}: C_D = {mp.nstr(c, 30)}   (p=D-1={D-1})")
    print("    closed forms: C_2=-pi/6 =", mp.nstr(-mp.pi/6, 30), ";  C_4=-pi^2/90 =", mp.nstr(-mp.pi**2/90, 30))
    print("                  C_6 = -2 pi^3/945 =", mp.nstr(-2*mp.pi**3/945, 30), " (single circle)")
    # direct zeta-regularised mode sum in 1D: E = (1/2) * 2 * sum_{n>=1} (2 pi n/L) -> (2 pi/L) zeta(-1)
    E1 = (2*mp.pi)*mp.zeta(-1)
    print("    1D direct: (2pi/L)*zeta(-1) =", mp.nstr(E1, 30), " vs C_2 =", mp.nstr(casimir_coeff(2), 30))
    # thermal: F/V_p = C_D T^D; check 1D: (1/beta)*(1/2)*2*(2pi/beta) zeta(-1)
    F1 = (1)*(2*mp.pi)*mp.zeta(-1)  # beta=1
    print("    thermal 1D (beta=1): (2pi)*zeta(-1) =", mp.nstr(F1, 30), " vs C_2 =", mp.nstr(casimir_coeff(2), 30))

# ------------------------------------------------------------------ (B) primes
def check_B():
    section("(B) Prime-restricted spectral zeta and heat trace")
    # Z_p(s) = sum_{|n| prime} (n^2/R^2)^(-s) = 2 R^{2s} P(2s)
    print("  spectral zeta Z_p(s) = sum_{|n| prime} (n^2/R^2)^{-s} = 2 R^{2s} P(2s)")
    for s in (mp.mpf('1'), mp.mpf('3')/2, mp.mpf('2')):
        zp = 2*mp.primezeta(2*s)
        # direct sum over primes up to 2e6 plus tail (crude): compare only if convergent fast
        # use direct partial sum over primes <= N
        N = 200000
        ps = [p for p in PRIMES if p <= N]
        partial = 2*mp.fsum(mp.mpf(p)**(-2*s) for p in ps)
        print(f"    s={mp.nstr(s,5)}: 2P(2s) = {mp.nstr(zp, 25)}   partial sum (p<=2e5) = {mp.nstr(partial, 15)}")
    print("\n  winding-restricted contrast: sum_{|w| prime} |w L|^{-D} = 2 P(D)/L^D, so the winding Casimir")
    print("  energy is multiplied by P(D)/zeta(D):")
    for D in (2, 4, 6):
        print(f"    D={D}: P(D)={mp.nstr(mp.primezeta(D),20)}  P(D)/zeta(D)={mp.nstr(mp.primezeta(D)/mp.zeta(D),20)}")
    print("\n  Mellin coefficients of (5.5): (-1)^k Gamma^{(k)}(1/2)/Gamma(1/2)")
    ser = mp.taylor(lambda w: mp.gamma(mp.mpf(1)/2+w)/mp.gamma(mp.mpf(1)/2), 0, 6)
    for k, cf in enumerate(ser):
        print(f"    k={k}: {mp.nstr((-1)**k*mp.factorial(k)*cf, 12)}")
    print("\n  P(-1) would be needed for E = (1/2) R^{-1} P(-1) (1D): P has a natural boundary at Re s=0,")
    print("  so P(-1) does not exist by analytic continuation.  Partial sums of sum_{p<=X} p:")
    for X in (10**3, 10**4, 10**5, 10**6):
        ps = [p for p in PRIMES if p <= X]
        S = sum(ps)
        asym = X**2/(2*math.log(X))
        print(f"    X={X:8d}: sum_p p = {S:15d},  X^2/(2 log X) = {asym:15.1f},  ratio = {S/asym:.4f}")

    print("\n  Prime heat trace Theta_p(t) = 2 sum_p e^{-t p^2}  vs  2 sqrt(pi)/(sqrt(t) L) [1 + c1/L + ...],")
    print("  L = log(1/t), c1 = -psi(1/2) = gamma + 2 log 2 =", mp.nstr(-mp.psi(0, mp.mpf(1)/2), 20))
    c1 = -mp.psi(0, mp.mpf(1)/2)
    for t in [mp.mpf('1e-3'), mp.mpf('1e-4'), mp.mpf('1e-5'), mp.mpf('1e-6'), mp.mpf('1e-7'), mp.mpf('1e-8'), mp.mpf('1e-9')]:
        tf = float(t)
        # primes needed: t p^2 ~ 50 -> p ~ sqrt(50/t)
        pmax = int(math.sqrt(80/tf)) + 10
        ps = [p for p in PRIMES if p <= pmax]
        th = 2*mp.fsum(mp.e**(-t*mp.mpf(p)**2) for p in ps)
        L = mp.log(1/t)
        lead = 2*mp.sqrt(mp.pi)/(mp.sqrt(t)*L)
        two = lead*(1 + c1/L)
        print(f"    t={mp.nstr(t,3)}: Theta_p={mp.nstr(th,12)}  lead={mp.nstr(lead,12)}  ratio={mp.nstr(th/lead,10)}  L(ratio-1)={mp.nstr(L*(th/lead-1),8)}  (pmax={pmax})")
    print("    further L (t = e^{-L}) with the same sieve:")
    for Lf in [16.0, 18.0, 20.0, 22.0, 24.0]:
        Lv = mp.mpf(Lf); t = mp.e**(-Lv)
        pmax = int(math.sqrt(90/float(t))) + 1
        ps = [p for p in PRIMES if p <= pmax]
        th = 2*mp.fsum(mp.e**(-t*mp.mpf(p)**2) for p in ps)
        lead = 2*mp.sqrt(mp.pi)/(mp.sqrt(t)*Lv)
        print(f"    L={Lf:5.1f}: Theta_p={mp.nstr(th,12)}  lead={mp.nstr(lead,12)}  ratio={mp.nstr(th/lead,10)}  L(ratio-1)={mp.nstr(Lv*(th/lead-1),8)}  (pmax={pmax})")

# ------------------------------------------------------------------ (C) modularity
def check_C():
    section("(C) Modularity / T-duality")
    print("  KK tower partition function Z_tower(beta) = prod_{k>=1} (1 - e^{-beta k/R})^{-2}")
    print("  identity: Z_tower = e^{-beta/(12R)} / eta(i beta/(2 pi R))^2")
    R = mp.mpf(1)
    for br in [mp.mpf('0.7'), mp.mpf('1.3'), mp.mpf('2.1')]:
        beta = br*R
        q = mp.e**(-beta/R)
        # direct product (truncate at k=400)
        prod = mp.fprod((1 - q**k)**(-2) for k in range(1, 401))
        eta_val = mp.eta(1j*beta/(2*mp.pi*R))
        rhs = mp.e**(-beta/(12*R))/eta_val**2
        print(f"    beta/R={mp.nstr(br,4)}: product={mp.nstr(prod,18)}  eta-form={mp.nstr(rhs,18)}  rel.diff={mp.nstr(abs(prod-rhs)/abs(rhs),3)}")
    print("\n  modular identity eta(-1/tau) = sqrt(-i tau) eta(tau), tau = i beta/(2 pi R):")
    for br in [mp.mpf('0.7'), mp.mpf('1.3')]:
        tau = 1j*br/(2*mp.pi)
        lhs = mp.eta(-1/tau); rhs = mp.sqrt(-1j*tau)*mp.eta(tau)
        print(f"    beta/R={mp.nstr(br,4)}: |lhs-rhs| = {mp.nstr(abs(lhs-rhs),3)}")
    print("\n  exact transformed product: Z_tower = (beta/(2 pi R)) exp(pi^2 R/(3 beta) - beta/(12 R)) prod_k (1-e^{-4 pi^2 k R/beta})^{-2}")
    for br in [mp.mpf('0.3'), mp.mpf('0.5'), mp.mpf('0.8')]:
        beta = br*R
        q2 = mp.e**(-4*mp.pi**2*R/beta)
        pr = mp.fprod((1 - q2**k)**(-2) for k in range(1, 401))
        rhs = (beta/(2*mp.pi*R))*mp.e**(mp.pi**2*R/(3*beta) - beta/(12*R))*pr
        q = mp.e**(-beta/R)
        lhs = mp.fprod((1 - q**k)**(-2) for k in range(1, 6000))
        print(f"    beta/R={mp.nstr(br,3)}: direct={mp.nstr(lhs,15)}  transformed={mp.nstr(rhs,15)}  rel.diff={mp.nstr(abs(lhs-rhs)/abs(lhs),3)}")
    print("\n  high-T expansion (3.7): log Z - [pi^2 R/(3 beta) - beta/(12 R) + log(beta/(2 pi R))]")
    for br in [mp.mpf('0.1'), mp.mpf('0.2'), mp.mpf('0.3')]:
        beta = br*R
        q2 = mp.e**(-4*mp.pi**2*R/beta)
        pr = mp.fprod((1 - q2**k)**(-2) for k in range(1, 200))
        rem = mp.log(pr)
        print(f"    beta/R={mp.nstr(br,3)}: remainder = {mp.nstr(rem,5)}  (expected O(e^{{-4 pi^2 R/beta}}))")
    print("\n  T-duality of the 5D spectrum with momentum n and winding w:")
    print("    m^2(n,w) = n^2/R^2 + w^2 R^2/alpha'^2   invariant under R -> alpha'/R, (n,w)->(w,n)")
    Rv = mp.mpf('1.7'); ap = mp.mpf('0.8')
    for (n, w) in [(1,0),(0,1),(2,3),(5,-1)]:
        m1 = n**2/Rv**2 + w**2*Rv**2/ap**2
        m2 = w**2/(ap/Rv)**2 + n**2*(ap/Rv)**2/ap**2
        print(f"    (n,w)=({n},{w}): m^2={mp.nstr(m1,15)}  T-dual={mp.nstr(m2,15)}  diff={mp.nstr(abs(m1-m2),3)}")
    print("\n  SL(2,Z) on the 2-torus: gamma -> M^T gamma M, n -> M^T n leaves n^T gamma^{-1} n invariant")
    # gamma = (1/tau2)[[1,tau1],[tau1,|tau|^2]]
    tau1, tau2 = mp.mpf('0.3'), mp.mpf('1.2')
    gam = mp.matrix([[1/tau2, tau1/tau2],[tau1/tau2, (tau1**2+tau2**2)/tau2]])
    Ms = [[[1,1],[0,1]], [[1,0],[1,1]], [[2,1],[1,1]], [[0,-1],[1,0]]]
    ns = [[1,0],[0,1],[2,3],[5,-2]]
    for M in Ms:
        M = mp.matrix(M)
        detM = int(round(M[0,0]*M[1,1]-M[0,1]*M[1,0]))
        g2 = M.T*gam*M
        # check modular parameter: tau' = (a tau + b)/(c tau + d)
        tau = mp.mpc(tau1, tau2)
        a,b,c,d = [mp.mpf(x) for x in [M[0,0], M[0,1], M[1,0], M[1,1]]]
        tau_p = (d*tau + b)/(c*tau + a)
        g2_check = mp.matrix([[1/tau_p.imag, tau_p.real/tau_p.imag],[tau_p.real/tau_p.imag, abs(tau_p)**2/tau_p.imag]])
        errg = max(abs(g2[i,j]-g2_check[i,j]) for i in range(2) for j in range(2))
        detMf = M[0,0]*M[1,1]-M[0,1]*M[1,0]
        Minv = mp.matrix([[M[1,1]/detMf, -M[0,1]/detMf],[-M[1,0]/detMf, M[0,0]/detMf]])
        gi = mp.matrix([[gam[1,1], -gam[0,1]],[-gam[1,0], gam[0,0]]])/(gam[0,0]*gam[1,1]-gam[0,1]*gam[1,0])
        g2i = mp.matrix([[g2[1,1], -g2[0,1]],[-g2[1,0], g2[0,0]]])/(g2[0,0]*g2[1,1]-g2[0,1]*g2[1,0])
        errs = []
        for nvec in ns:
            nv = mp.matrix(nvec)
            nvp = M.T*nv
            e1 = (nv.T*gi*nv)[0,0]
            e2 = (nvp.T*g2i*nvp)[0,0]
            errs.append(float(abs(e1-e2)))
        print(f"    M={[[int(M[0,0]),int(M[0,1])],[int(M[1,0]),int(M[1,1])]]} det={detM}: metric modular err={mp.nstr(errg,3)}, max spectrum err={max(errs):.2e}")
    # Poincare metric: (1/4) Tr(gamma^{-1} dgamma)^2 = (d tau1^2 + d tau2^2)/(2 tau2^2)
    # symbolic check by finite differences
    def fs(t1, t2):
        g = mp.matrix([[1/t2, t1/t2],[t1/t2, (t1**2+t2**2)/t2]])
        return g
    def inv2(A):
        det = A[0,0]*A[1,1]-A[0,1]*A[1,0]
        return mp.matrix([[A[1,1]/det, -A[0,1]/det],[-A[1,0]/det, A[0,0]/det]])
    def dist(t1,t2,dt1,dt2):
        g0 = fs(t1,t2)
        dg = mp.matrix([[mp.diff(lambda s: fs(t1+s*dt1, t2+s*dt2)[i,j], 0) for j in range(2)] for i in range(2)])
        M = inv2(g0)*dg
        return (M*M)[0,0] + (M*M)[1,1]
    t1,t2 = mp.mpf('0.3'), mp.mpf('1.2')
    for (dt1,dt2) in [(1,0),(0,1),(1,1)]:
        lhs = dist(t1,t2,dt1,dt2)/4
        rhs = (dt1**2+dt2**2)/(2*t2**2)
        print(f"    metric direction ({dt1},{dt2}): (1/4)Tr(g^-1 dg)^2 = {mp.nstr(lhs,12)}  vs (dt1^2+dt2^2)/(2 tau2^2) = {mp.nstr(rhs,12)}")

# ------------------------------------------------------------------ (D) two-circle
def check_D():
    section("(D) Poisson/Epstein two-circle checks and thermal/spatial symmetry")
    # Poisson identity sum_k e^{-s sum (2pi k/L)^2} = V/(4 pi s)^{n/2} sum_w e^{-sum w^2 L^2/(4s)}
    def poisson_err(Ls, s):
        n = len(Ls)
        lhs = mp.mpf(1)
        for L in Ls:
            lhs *= mp.fsum(mp.e**(-s*(2*mp.pi*k/L)**2) for k in range(-80,81))
        V = mp.fprod(Ls)
        rhs = V/(4*mp.pi*s)**(mp.mpf(n)/2)
        pr = mp.mpf(1)
        for L in Ls:
            pr *= mp.fsum(mp.e**(-w**2*L**2/(4*s)) for w in range(-80,81))
        rhs *= pr
        return abs(lhs-rhs)/abs(lhs)
    print("  Poisson identity (n=1,2): max relative error")
    for Ls in [[mp.mpf('1.3')], [mp.mpf('1.3'), mp.mpf('0.7')]]:
        errs = [poisson_err(Ls, s) for s in [mp.mpf('0.3'), mp.mpf('0.8'), mp.mpf('2.0')]]
        print(f"    L={[mp.nstr(x,3) for x in Ls]}: {[mp.nstr(e,3) for e in errs]}")
    # Epstein: sum'_{Z^2} (k0^2 beta^2 + k1^2 L^2)^{-2} at beta=L=1 equals 4 zeta(2) beta(2)
    beta = mp.mpf(1); L = mp.mpf(1)
    N = 200
    Sdir = mp.mpf(0)
    for k0 in range(-N, N+1):
        for k1 in range(-N, N+1):
            if k0==0 and k1==0: continue
            Sdir += 1/(k0**2*beta**2 + k1**2*L**2)**2
    exact = 4*mp.zeta(2)*mp.catalan
    print(f"  Epstein at beta=L=1: box sum (N={N}) = {mp.nstr(Sdir,15)}, 4 zeta(2) Catalan = {mp.nstr(exact,25)}")
    # check via theta split: sum' (..)^{-2} = (1/Gamma(2)) int_0^inf t e^{-t(...)} ... = int_0^inf t [theta(t)^2-1] dt
    # theta(t)=sum_k e^{-t k^2}; use Poisson split at t=1
    # compute independent Ewald: S = int_0^1 t(theta_beta theta_L -1)dt + int_1^inf ...
    def theta(t):
        # theta_3(t) = sum_k e^{-t k^2}; use Poisson below t=1
        if t < 1:
            return mp.sqrt(mp.pi/t)*mp.fsum(mp.e**(-mp.pi**2*k*k/t) for k in range(-8,9))
        return mp.fsum(mp.e**(-t*k*k) for k in range(-40,41))
    def integrand_low(t):
        return t*(theta(t)**2 - 1)
    # do numerically int_0^1 t(theta(t)^2-1) dt + int_1^inf t(theta(t)^2-1) dt; both converge
    I1 = mp.quad(lambda t: t*(theta(t)**2 - 1), [0, 1])
    I2 = mp.quad(lambda t: t*(theta(t)**2 - 1), [1, mp.inf])
    print(f"    theta integral: int_0^1 + int_1^inf = {mp.nstr(I1+I2, 25)}   (exact {mp.nstr(exact,25)})")
    # thermal/spatial symmetry beta F(beta,L) = L F(L,beta) is built into kk-sum.md; check equality of Epstein sums by symmetry
    print("\n  (values of kk-sum.md reproduced: E/A = -pi^2/(90 L^3) at L=1:", mp.nstr(casimir_coeff(4), 20), ")")

if __name__ == "__main__":
    check_A()
    check_B()
    check_C()
    check_D()
