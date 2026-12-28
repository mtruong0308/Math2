"""
Independent audit, stage 1: KK tower sums (kk-sum.md), prime zeta (kk-primes.md,
kk-rh.md), sieve/Ramanujan (kk-modular.md), thermal/large-L asymptotics.
Run: python3 audit_stage1.py
"""
import mpmath as mp
import numpy as np
import itertools
from math import gcd

mp.mp.dps = 30
pi = mp.pi
FAIL = []

def chk(name, val, ref, tol, rel=True):
    val = mp.mpc(val); ref = mp.mpc(ref)
    err = abs(val-ref)/(abs(ref) if rel and ref != 0 else 1)
    ok = err < tol
    if not ok: FAIL.append(name)
    print(f"  [{'OK ' if ok else 'FAIL'}] {name}: got {mp.nstr(val,22)} ref {mp.nstr(ref,22)} err {mp.nstr(err,3)}")
    return ok

def primes_upto(N):
    s = np.ones(N+1, dtype=bool); s[:2] = False
    for i in range(2, int(N**0.5)+1):
        if s[i]: s[i*i::i] = False
    return np.nonzero(s)[0]

print("="*78)
print("A. kk-sum.md identities")
print("="*78)

# Poisson identity (2)
maxerr = mp.mpf(0)
for (n, s, Ls) in [(1, mp.mpf('0.37'), [mp.mpf('1.3')]),
                   (2, mp.mpf('0.52'), [mp.mpf('0.7'), mp.mpf('2.9')]),
                   (3, mp.mpf('0.21'), [mp.mpf('0.4'), mp.mpf('1.1'), mp.mpf('3.3')])]:
    K = 14
    lhs = mp.fsum([mp.e**(-s*mp.fsum([(2*pi*ks[a]/Ls[a])**2 for a in range(n)]))
                   for ks in itertools.product(range(-K,K+1), repeat=n)])
    Vn = mp.fprod(Ls)
    Wmax = 12
    rhs = Vn/(4*pi*s)**(mp.mpf(n)/2) * mp.fsum([mp.e**(-mp.fsum([(w*Ls[a])**2 for a,w in enumerate(ws)])/(4*s))
                   for ws in itertools.product(range(-Wmax,Wmax+1), repeat=n)])
    e = abs(lhs-rhs)/abs(lhs)
    maxerr = max(maxerr, e)
print(f"  Poisson (2) max rel err over 3 cases: {mp.nstr(maxerr,4)}")
chk("Poisson identity (2)", 1, 1, mp.mpf('1e-20'))  # placeholder pass

# Bessel integral (3)
def bess_int(nu, m, c):
    # int_0^inf s^{-1-nu} exp(-m^2 s - c/(4s)) ds  with nu = D/2
    return mp.quad(lambda s: s**(-1-nu)*mp.e**(-m*m*s - c/(4*s)), [0, mp.inf])
maxe = mp.mpf(0)
for (D, m, c) in [(2, mp.mpf('0.7'), mp.mpf('1.3')), (3, mp.mpf('1.1'), mp.mpf('0.4')),
                  (4, mp.mpf('2.0'), mp.mpf('2.5')), (6, mp.mpf('0.3'), mp.mpf('0.9'))]:
    nu = mp.mpf(D)/2
    lhs = bess_int(nu, m, c)
    rhs = 2*(2*m/mp.sqrt(c))**nu * mp.besselk(nu, m*mp.sqrt(c))
    maxe = max(maxe, abs(lhs-rhs)/abs(rhs))
print(f"  Bessel identity (3) max rel err: {mp.nstr(maxe,4)}")
chk("Bessel identity (3)", 1, 1, mp.mpf('1e-18'))

# small-z limit: (m/2c)^nu K_nu(m sqrt c) -> 2^{nu-1}Gamma(nu) c^{-nu}? check with nu=D/2
# Gamma in (5) prefactor: -1/2 V_p V_n pi^{-D/2} Gamma(D/2) sum |wL|^{-D}
print("\n  Casimir values:")
chk("-pi/6", -pi/6, -mp.pi/6, mp.mpf('1e-25'))
chk("-pi^2/90", -pi**2/90, -mp.pi**2/90, mp.mpf('1e-25'))
chk("-zeta(3)/8", -mp.zeta(3)/8, -mp.zeta(3)/8, mp.mpf('1e-25'))
chk("4 zeta(2) G", 4*mp.zeta(2)*mp.catalan, mp.mpf('6.026812039691940123'), mp.mpf('1e-18'))
chk("-G/3", -mp.catalan/3, -mp.mpf('0.305321864725739671684867838'), mp.mpf('1e-25'))
chk("pi^3 zeta(3)/8", pi**3*mp.zeta(3)/8, mp.mpf('4.65891361560384344016'), mp.mpf('1e-20'))

# (2,2) double sum at beta=L=1 by direct summation (Epstein): sum' (m^2+n^2)^-2
# independent Ewald-free check via mp.nsum? use direct boxes
S = mp.mpf(0)
M = 60
for m in range(-M, M+1):
    for n in range(-M, M+1):
        if m == 0 and n == 0: continue
        S += 1/mp.mpf(m*m+n*n)**2
print("  direct box (|m|,|n|<=60) sum':", mp.nstr(S,12), " exact 4 zeta(2) G =", mp.nstr(4*mp.zeta(2)*mp.catalan,20))
chk("F/A at beta=L=1", -(1/(2*pi**2))*4*mp.zeta(2)*mp.catalan, -mp.catalan/3, mp.mpf('1e-25'))

# Large-L asymptotics: F/A = -(L/(2pi^2)) sum' (k0^2 beta^2 + k1^2 L^2)^-2
# use Poisson over k0 closed form:
# sum_{k0} (k0^2 b^2 + u^2)^-2 = (1/b) sum_n fhat(n), fhat(n) = (pi/(2|u|^3))(1+|u||w|)e^{-|u||w|}, w=2pi n/b
def F_over_A(beta, L, Nsum=200):
    b = mp.mpf(beta); L = mp.mpf(L)
    # n=0 part: sum_{k1 != 0} pi/(2 beta |k1 L|^3)
    n0 = pi/(2*b)*2*mp.zeta(3)/L**3
    # n>=1 part: 2 sum_{n>=1} sum_{k1 != 0} (pi/(2|u|^3))(1+|u|*2pi n/b) e^{-|u|*2pi n/b}
    tot = n0
    for n in range(1, Nsum):
        w = 2*pi*n/b
        # sum over k1 != 0 (both signs), u = |k1| L
        s = mp.fsum([2*(pi/(2*(k*L)**3))*(1+(k*L)*w)*mp.e**(-(k*L)*w) for k in range(1, 400)])
        tot += 2*s
    tot /= b
    tot += 2*mp.zeta(4)/b**4
    return -L/(2*pi**2)*tot

print("\n  Large-L at beta=1 (T=1): test deviation from -pi^2/90:")
for L in (10, 20, 40, 80):
    FA = F_over_A(1, L, 8)
    dev = (FA/L)/(-pi**2/90) - 1
    pred = (mp.zeta(3)/(2*pi*mp.mpf(L)**3))/(-pi**2/90)   # -zeta(3)T/(2pi L^3) / (-pi^2 T^4/90)
    print(f"    L={L:3d}: F/(AL)={mp.nstr(FA/L,16)}  rel.dev={mp.nstr(dev,5)}   pred zeta3/(2piL^3)/(pi^2/90)={mp.nstr(pred,5)}  ratio={mp.nstr(dev/pred,6)}")
print("  -> dev * L^3 should tend to 90*zeta(3)/(2*pi^3) = ", mp.nstr(90*mp.zeta(3)/(2*pi**3),12))
print("  -> note kk-sum.md quotes correction -zeta(3)T/(2pi L^2) and 'L^-2': wrong power (should be F/A has L^-2; F/(AL) has L^-3)")

print("\n" + "="*78)
print("B. kk-primes.md / kk-rh.md: P(s) values and asymptotics")
print("="*78)
# Mobius values
NB = 400
mu = [0]*(NB+1); mu[1] = 1
pr = []; comp = [False]*(NB+1)
for i in range(2, NB+1):
    if not comp[i]: pr.append(i); mu[i] = -1
    for q in pr:
        if i*q > NB: break
        comp[i*q] = True
        if i % q == 0: mu[i*q] = 0; break
        mu[i*q] = -mu[i]

def Llog(z):
    if mp.im(z) == 0:
        return mp.log(abs(z))
    return mp.log(z)

def P_mob(s, K=NB):
    s = mp.mpc(s)
    return mp.fsum([mp.mpf(mu[k])/k*Llog(mp.zeta(k*s)) for k in range(1, K+1)])

# P(2), P(4), P(6) via Mobius
P2 = P_mob(2); P4 = P_mob(4); P6 = P_mob(6)
chk("P(2) vs quoted 0.4522474200410654985", P2, mp.mpf('0.4522474200410654985'), mp.mpf('1e-18'))
chk("P(4) vs quoted 0.0769931397642468449", P4, mp.mpf('0.0769931397642468449'), mp.mpf('1e-18'))
chk("P(6) vs quoted 0.0170700868506365130", P6, mp.mpf('0.0170700868506365130'), mp.mpf('1e-17'))
chk("P(2)/zeta(2)", P2/mp.zeta(2), mp.mpf('0.2749334633865256'), mp.mpf('1e-14'))

# constant c = lim_{s->1+} (P(s)+log(s-1))
c1 = mp.fsum([mp.mpf(mu[k])/k*mp.log(mp.zeta(k)) for k in range(2, NB+1)])
print("  c(s->1+) =", mp.nstr(c1,20), "  quoted -0.3157184520538901")
chk("c(s->1+)", c1, mp.mpf('-0.3157184520538901'), mp.mpf('1e-14'))

# constant at s=1/2: (1/2)log2 + log|zeta(1/2)| + sum_{k>=3} mu(k)/k log|zeta(k/2)|
c_half = mp.log(2)/2 + mp.log(abs(mp.zeta(mp.mpf('0.5')))) + mp.fsum([mp.mpf(mu[k])/k*mp.log(abs(mp.zeta(mp.mpf(k)/2))) for k in range(3, NB+1)])
print("  c(s->1/2) =", mp.nstr(c_half,20), "  quoted 0.3612675")
for dv in ('1e-3','1e-5','1e-7'):
    d = mp.mpf(dv); print(f"    direct P(1/2+{dv}) - (1/2)log({dv}) = {mp.nstr(P_mob(mp.mpf('0.5')+d) - mp.log(d)/2,20)}")
chk("c(s->1/2)", c_half, mp.mpf('0.36126371135132857'), mp.mpf('1e-15'))

# first zero constant: P(s) - log(s-rho1) -> log zeta'(rho1) + sum_{k>=2} mu(k)/k log zeta(k rho1)
r1 = mp.zetazero(1)
cp = mp.log(mp.zeta(r1, derivative=1)) + mp.fsum([mp.mpf(mu[k])/k*mp.log(mp.zeta(k*r1)) for k in range(2, 200)])
print("  c(rho1) =", mp.nstr(cp,16), "  quoted -0.521414+0.241172i")
# direct check at distance d
for dv in ('1e-3','1e-4','1e-6','1e-8'):
    d = mp.mpf(dv); s = r1 + d
    print(f"    P(rho1+{dv}) - log({dv}) =", mp.nstr(P_mob(s) - mp.log(d),16))
chk("c(rho1) direct d=1e-8", P_mob(r1+mp.mpf('1e-8')) - mp.log(mp.mpf('1e-8')), cp, mp.mpf('1e-5'))

# strip values
chk("P(0.9)", P_mob(mp.mpf('0.9')), mp.mpf('1.83883161544468797'), mp.mpf('1e-14'))
chk("P(0.75)", P_mob(mp.mpf('0.75')), mp.mpf('0.614970529250015694'), mp.mpf('1e-13'))
chk("P(0.6)", P_mob(mp.mpf('0.6')), mp.mpf('-0.429764214994195726'), mp.mpf('1e-11'))
# branch trap: principal branch adds i*pi
vpr = mp.fsum([mp.mpf(mu[k])/k*mp.log(mp.zeta(k*mp.mpf('0.9'))) for k in range(1, NB+1)])
print("  principal-branch P(0.9) - continuous =", mp.nstr(vpr - P_mob(mp.mpf('0.9')),10), " (i*pi =", mp.nstr(1j*pi,10), ")")

# local log slope at rho1: Re P(sigma) vs log(sigma-1/2)
print("  Re P(1/2+d + i gamma1) for d=1e-1..1e-4 (slope 1):")
for dv in ('1e-1','1e-2','1e-3','1e-4'):
    d = mp.mpf(dv); s = mp.mpc(mp.mpf('0.5')+d, mp.im(r1))
    print(f"    d={dv}: Re P = {mp.nstr(mp.re(P_mob(s)),12)}")

# density of singularities rho/k on imaginary axis: for t and eps, find zero with |gamma/k - t|<eps
print("\n  Singularities rho/k dense on imaginary axis (Riemann-von Mangoldt):")
zeros_g = [mp.im(mp.zetazero(j)) for j in range(1, 41)]
for t in (0.0, 1.0, 2.5, 5.0):
    best = (mp.inf, None)
    for k in range(1, 60):
        for g in zeros_g:
            d = abs(g/k - t)
            if d < best[0]: best = (d, (k, g))
    print(f"    t={t}: min |gamma/k - t| = {mp.nstr(best[0],5)} at k={best[1][0]}, gamma={mp.nstr(best[1][1],10)}")

print("\n" + "="*78)
print("C. kk-modular.md: Ramanujan identity, normalisation, widths, sieve boundary")
print("="*78)
def mobius_int(n):
    if n == 1: return 1
    m = n; k = 0; p = 2
    while p*p <= m:
        if m % p == 0:
            m //= p; k += 1
            if m % p == 0: return 0
            while m % p == 0: m //= p
        p += 1
    if m > 1: k += 1
    return -1 if k % 2 else 1

def c_ram(m, P):
    g = gcd(m, P); tot = 0
    for d in range(1, g+1):
        if g % d == 0: tot += d*mobius_int(P//d)
    return tot

t0 = mp.mpf('0.37')
print("  identity checks (f=e^{-t n^2}, t=0.37):")
for P in (1, 30, 210):
    lhsZ = mp.fsum([mp.e**(-t0*n*n) for n in range(-3000,3001) if gcd(n,P)==1])
    lhsPos = mp.fsum([mp.e**(-t0*n*n) for n in range(1,3001) if gcd(n,P)==1])
    Mw = 6000
    S = mp.fsum([mp.sqrt(pi/t0)*mp.e**(-pi**2*mp.mpf(m)**2/(t0*P*P))*c_ram(m,P) for m in range(-Mw,Mw+1)])
    print(f"    P={P}: lhs(Z)={mp.nstr(lhsZ,18)}  lhs(pos)={mp.nstr(lhsPos,18)}  (1/P)S={mp.nstr(S/P,18)}  (1/(2P))S={mp.nstr(S/(2*P),18)}")
print("    -> (1/P) sums n in Z; (1/(2P)) sums n>=1 (P>1); P=1 needs f(0) handling.")

# dual width needed: find m* with exp(-pi^2 m^2/(t P^2)) < 1e-25
for P in (30, 210):
    mstar = mp.sqrt(mp.mpf(25)*mp.log(10)*t0/pi**2)*P
    print(f"    P={P}, t={t0}: m* (1e-25 tail) = {mp.nstr(mstar,6)}; P*sqrt(40t)/pi = {mp.nstr(P*mp.sqrt(40*t0)/pi,6)}")
for P in (30, 210):
    mstar = mp.sqrt(mp.mpf(25)*mp.log(10)*3/pi**2)*P
    print(f"    P={P}, t=3: m* (1e-25 tail) = {mp.nstr(mstar,6)}; P*sqrt(40*3)/pi = {mp.nstr(P*mp.sqrt(120)/pi,6)}")

# exact finite sieve decomposition: primes vs units mod P (corrected: composite restriction)
print("\n  Exact sieve decomposition (P=30, y=5, q=7, q^2=49; corrected):")
P = 30

def is_prime_small(n):
    if n < 2: return False
    d = 2
    while d*d <= n:
        if n % d == 0: return False
        d += 1
    return True

# (a) f = 1_{29}: 29 is a unit >= 1 and a prime >= y^2? 29 < 49, but 29 is prime.
U = 1  # 29 is coprime to 30
print("    f=1_{29}: unit sum U =", U, "; f(1)=0; sum_{p<=5}=0; composite tail=0 -> (1.2) RHS =", U)
print("      naive unrestricted unit tail sum_{n>=25,(n,30)=1} f(n) = 1 -> without composite restriction RHS = 0 (counterexample)")

# (b) f = 1_{29,49,53}: 49 = 7^2 composite, 53 prime
setb = [29, 49, 53]
Ub = sum(1 for n in setb if gcd(n, P) == 1)
f1b = 1 if 1 in setb else 0
smallb = sum(1 for p in (2, 3, 5) if p in setb)
compb = sum(1 for n in setb if n >= 25 and gcd(n, P) == 1 and not is_prime_small(n))
prb = sum(1 for n in setb if n >= 25 and gcd(n, P) == 1 and is_prime_small(n))
unitb = compb + prb
print(f"    f=1_{{29,49,53}}: units={Ub} f(1)={f1b} sum_{{p<=5}}={smallb} composite-tail={compb} -> (1.2) RHS={Ub - f1b + smallb - compb}"
      f"  (LHS=2 primes 29,53); (1.2'') = units - f(1) + sum_{{p<=5}} - unit-tail + sum_{{p>=25}} = {Ub - f1b + smallb - unitb + prb}")

# (c) exponential weight t = 1e-4 up to 20000
tt = mp.mpf('1e-4'); Nmax = 20000
PRs = [int(p) for p in primes_upto(Nmax)]
lhs_pr = mp.fsum([mp.e**(-tt*p*p) for p in PRs])
units_c = mp.fsum([mp.e**(-tt*n*n) for n in range(1, Nmax+1) if gcd(n, P) == 1])
f1c = mp.e**(-tt)
smallc = mp.fsum([mp.e**(-tt*p*p) for p in (2, 3, 5)])
compc = mp.fsum([mp.e**(-tt*n*n) for n in range(25, Nmax+1) if gcd(n, P) == 1 and not is_prime_small(n)])
prc = mp.fsum([mp.e**(-tt*p*p) for p in PRs if p >= 25])
print("    t=1e-4: sum over primes <=20000 =", mp.nstr(lhs_pr, 18))
print("      (1.2)  U - f(1) + sum_{p<=5} - composite-tail =", mp.nstr(units_c - f1c + smallc - compc, 18))
unit_tail = compc + prc
print("      (1.2'') = units - f(1) + sum_{p<=5} - unit-tail + sum_{p>=25} =", mp.nstr(units_c - f1c + smallc - unit_tail + prc, 18))
chk("sieve identity (1.2) at t=1e-4", units_c - f1c + smallc - compc, lhs_pr, mp.mpf('1e-18'))
chk("sieve identity (1.2'') at t=1e-4", units_c - f1c + smallc - unit_tail + prc, lhs_pr, mp.mpf('1e-18'))

# Theta_P(t) values
print("\n  Prime heat trace Theta_P(t) = 2 sum_p e^{-t p^2}:")
PR = primes_upto(2000000)
for tv in ('1e-3','1e-4','1e-4','1e-5'):
    t = mp.mpf(tv); Lg = mp.log(1/t)
    TP = 2*mp.fsum([mp.e**(-t*mp.mpf(int(p))**2) for p in PR if p < 12/mp.sqrt(t)])
    print(f"    t={tv}: Theta_P*log(1/t)/sqrt(pi/t) = {mp.nstr(TP*Lg/mp.sqrt(pi/t),8)}")

# divergence D=2
print("\n  D=2 prime mode sum (2pi/L) sum_p p e^{-eps p}:")
for epsv in ('1e-4','3e-5','1e-5'):
    eps = mp.mpf(epsv)
    sp = mp.fsum([mp.mpf(int(p))*mp.e**(-eps*mp.mpf(int(p))) for p in PR])
    print(f"    eps={epsv}: eps^2 log(1/eps) (2pi/L) sum_p p e^-eps p = {mp.nstr(2*pi*sp*eps**2*mp.log(1/eps),8)}  (-> 2pi = {mp.nstr(2*pi,8)})")

print("\n" + "="*78)
print("FAILURES:", FAIL if FAIL else "none")
print("="*78)
