#!/usr/bin/env python3
"""
Reproducible certificates for REPORT.md (swarm smxut12bf, member m6).

Sections:
  1. Prime-zeta constants C1, B1, C_{1/2} and P(s) values (Möbius/log-zeta).
  2. Weil explicit formula (W) for Gaussian test functions.
  3. The Weil quadratic form Q(f) for Gaussian f: geometric (prime-only)
     side versus zeros side.
  4. Half-line explicit formula (de Bruijn-type form) for a test function
     vanishing at u=0.
  5. Riemann's explicit formula for Pi_0(x) at x=5,10,20,100 (K=200 zeros).

Run:  python3 weil_certificates.py
"""
import time
import numpy as np
import sympy as sp
import mpmath as mp

mp.mp.dps = 55
NMAX = 4_000_000

# ----------------------------------------------------------------------
# Sieve and prime-power table with high-precision log n and Lambda(n)
# ----------------------------------------------------------------------
def sieve_primes(n):
    s = np.ones(n + 1, dtype=bool)
    s[:2] = False
    for i in range(2, int(n**0.5) + 1):
        if s[i]:
            s[i*i::i] = False
    return np.nonzero(s)[0]

def build_prime_powers(nmax):
    primes = sieve_primes(nmax)
    pp = []
    for p in primes:
        pi = int(p)
        lp = mp.log(pi)
        q = pi
        while q <= nmax:
            pp.append((q, lp, mp.log(q)))   # (n, Lambda(n), log n)
            q *= pi
    pp.sort(key=lambda t: t[0])
    return pp

print("Building prime-power table up to", NMAX, "...", flush=True)
t0 = time.time()
PP = build_prime_powers(NMAX)
NS = [x[0] for x in PP]
print("  %d prime powers, %.2f s" % (len(PP), time.time() - t0), flush=True)

def sum_pp(maxn, func):
    import bisect
    i = bisect.bisect_right(NS, maxn)
    return mp.fsum(func(n, lp, ln) for n, lp, ln in PP[:i])

# ----------------------------------------------------------------------
# 1. P(s) constants and values
# ----------------------------------------------------------------------
print("\n=== 1. Prime zeta constants and values ===")
mu = lambda k: int(sp.mobius(k))

C1 = mp.fsum(mp.mpf(mu(k))/k * mp.log(mp.zeta(k))
             for k in range(2, 300) if mu(k) != 0)
B1 = mp.euler + C1
C_half = mp.log(abs(mp.zeta(mp.mpf(1)/2))) + mp.mpf(1)/2*mp.log(2)
C_half += mp.fsum(mp.mpf(mu(k))/k * mp.log(mp.zeta(mp.mpf(k)/2))
                  for k in range(3, 300) if mu(k) != 0)
print("C1 = lim_{s->1+} (P(s)+log(s-1)) =", mp.nstr(C1, 40))
print("B1 = C1 + gamma (Meissel-Mertens)   =", mp.nstr(B1, 40))
print("C_{1/2} = lim_{s->1/2+}(P(s)-1/2 log(s-1/2)) =", mp.nstr(C_half, 40))
# linear coefficient in P(s) = 1/2 log(s-1/2) + C_{1/2} + D_{1/2}(s-1/2) + ...
D_half = mp.zeta(mp.mpf(1)/2, derivative=1)/mp.zeta(mp.mpf(1)/2) - mp.euler
for k in range(3, 300):
    if mu(k):
        D_half += mu(k)*mp.zeta(mp.mpf(k)/2, derivative=1)/mp.zeta(mp.mpf(k)/2)
print("D_{1/2} = derivative at 1/2+ =", mp.nstr(D_half, 30))

# Direct convergence to C_{1/2}
print("\nDirect approach of P(s) - (1/2) log(s-1/2) to C_{1/2}:")
for eps in [mp.mpf('1e-4'), mp.mpf('1e-6'), mp.mpf('1e-8'), mp.mpf('1e-10')]:
    s = mp.mpf(1)/2 + eps
    val = mp.log(abs(mp.zeta(s))) - mp.mpf(1)/2*mp.log(mp.zeta(2*s))
    for k in range(3, 300):
        if mu(k):
            val += mp.mpf(mu(k))/k*mp.log(mp.zeta(k*s))
    val -= mp.mpf(1)/2*mp.log(eps)
    print("  eps=%8s  value=%s  diff=%s" %
          (mp.nstr(eps, 3), mp.nstr(val, 22), mp.nstr(val - C_half, 6)))

# P(s) values
print("\nRegularity at s=1/4 (non-squarefree k=4 term absent); real part of Möbius series:")
for K in [50, 100, 200, 300]:
    val = mp.mpc(0)
    for k in range(1, K+1):
        if mu(k):
            val += mp.mpf(mu(k))/k*mp.log(mp.zeta(k*mp.mpf(1)/4))
    print("  K=%3d  Re=%s  Im=%s" % (K, mp.nstr(mp.re(val), 22), mp.nstr(mp.im(val), 12)))

print("\nP(s) from Möbius/log-zeta (real branch on (1/2,1)):")
for s in [mp.mpf(2), mp.mpf('1.5'), mp.mpf('0.75')]:
    val = mp.fsum(mp.mpf(mu(k))/k * mp.log(mp.zeta(k*s))
                  for k in range(1, 301) if mu(k) != 0)
    # for 1/2<s<1 use real part (branch artifact +i*pi for k=1 principal log)
    if s < 1:
        # recompute with real log for k=1 and principal logs for k>=2 (all positive)
        val = mp.log(abs(mp.zeta(s))) + mp.fsum(
            mp.mpf(mu(k))/k*mp.log(mp.zeta(k*s)) for k in range(2, 301) if mu(k) != 0)
    print("  P(%s) = %s" % (mp.nstr(s, 6), mp.nstr(val, 35)))

# ----------------------------------------------------------------------
# 2. Weil explicit formula (W) for Gaussian F(x)=exp(-a x^2)
# ----------------------------------------------------------------------
print("\n=== 2. Weil explicit formula (W): Gaussian F(x)=exp(-a x^2) ===")
# Phi(1)+Phi(0) - sum_rho Phi(rho)
#   = sum_n Lambda(n)/sqrt(n) [F(log n)+F(-log n)]
#     - (1/(2 pi)) int_R phi(t)[-log pi + Re psi(1/4+i t/2)] dt
# phi(t)=sqrt(pi/a) exp(-t^2/(4a)), Phi(1/2+it)=phi(t).

def weil_explicit_gaussian(a, K=40):
    a = mp.mpf(a)
    phi = lambda t: mp.sqrt(mp.pi/a)*mp.exp(-t*t/(4*a))
    maxn = min(NMAX, int(mp.exp(mp.sqrt(160/a)) + 2))
    Psum = 2*sum_pp(maxn, lambda n, lp, ln: lp/mp.sqrt(n)*mp.exp(-a*ln*ln))
    Zsum = mp.mpf(0)
    for k in range(1, K+1):
        gam = mp.im(mp.zetazero(k))
        Zsum += 2*phi(gam)
    # Phi(1)=Phi(0)=phi(i/2)
    phi_i = mp.sqrt(mp.pi/a)*mp.exp((mp.mpf(1)/2)**2/(4*a))  # exp(1/(16a))
    LHS = 2*phi_i - Zsum
    def integrand(t):
        return phi(t)*(-mp.log(mp.pi) + mp.re(mp.psi(0, mp.mpf(1)/4 + 1j*t/2)))
    Arch = mp.quad(integrand, [-mp.inf, mp.inf])
    RHS = Psum - Arch/(2*mp.pi)
    return LHS, RHS, Psum, Arch

for a in [0.5, 1.0, 2.0]:
    L, R, P, A = weil_explicit_gaussian(a)
    print("a=%3.1f  LHS=%s" % (a, mp.nstr(L, 35)))
    print("        RHS=%s  residual=%s" % (mp.nstr(R, 35), mp.nstr(L-R, 5)))
    print("        Psum=%s  Arch=%s" % (mp.nstr(P, 20), mp.nstr(A, 20)))

# ----------------------------------------------------------------------
# 3. Q(f) for Gaussian f(x)=exp(-a x^2), geometric vs zeros
# ----------------------------------------------------------------------
print("\n=== 3. Gaussian Weil form Q(f): geometric (prime-only) vs zeros ===")
# Q(f) = sum_rho F((rho-1/2)/i)^2
# geometric x-space formula:
# Q(f) = 2 F(i/2)^2 - (gamma+log pi) g(0) + int_0^inf 2(e^{-2x}g(0)-e^{-x/2}g(x))/(1-e^{-2x}) dx
#        - 2 sum_n Lambda(n)/sqrt(n) g(log n),  g=f*f.
# For f=exp(-a x^2): g(x)=sqrt(pi/(2a)) exp(-a x^2/2),
# F(t)=sqrt(pi/a) exp(-t^2/(4a)), F(i/2)^2=(pi/a) exp(1/(8a)),
# zeros side: Q = 2 sum_{gamma>0} (pi/a) exp(-gamma^2/(2a)) under RH.

def Q_gaussian(a, K=60):
    a = mp.mpf(a)
    Qz = mp.fsum(2*(mp.pi/a)*mp.exp(-mp.im(mp.zetazero(k))**2/(2*a))
                 for k in range(1, K+1))
    g0 = mp.sqrt(mp.pi/(2*a))
    Fhalf2 = (mp.pi/a)*mp.exp(mp.mpf(1)/(8*a))
    def integrand(x):
        gx = g0*mp.exp(-a*x*x/2)
        return 2*(mp.exp(-2*x)*g0 - mp.exp(-x/2)*gx)/(1-mp.exp(-2*x))
    Arch = -(mp.euler + mp.log(mp.pi))*g0 + mp.quad(integrand, [0, 1, 5, mp.inf])
    maxn = min(NMAX, int(mp.exp(mp.sqrt(300/a)) + 2))
    Psum = 2*sum_pp(maxn, lambda n, lp, ln: lp/mp.sqrt(n)*g0*mp.exp(-a*ln*ln/2))
    Qg = 2*Fhalf2 + Arch - Psum
    return Qg, Qz, Fhalf2, Arch, Psum

for a in [10.0, 5.0, 3.0, 2.0, 1.0]:
    Qg, Qz, Fh, Ar, Ps = Q_gaussian(a)
    print("a=%4.1f  Q_geom=%s" % (a, mp.nstr(Qg, 30)))
    print("         Q_zeros=%s" % mp.nstr(Qz, 30))
    print("         Q_geom-Q_zeros=%s" % mp.nstr(Qg-Qz, 6))

# ----------------------------------------------------------------------
# 4. Half-line explicit formula for phi(u)=u^4 exp(-(u-4)^2)
# ----------------------------------------------------------------------
print("\n=== 4. Half-line explicit formula (test function vanishing to order 4 at u=0) ===")
# For phi supported in u>0:
# sum_n Lambda(n) phi(log n) = int_0^inf phi(u)e^u du
#    - sum_rho int_0^inf phi(u)e^{rho u} du - int_0^inf phi(u)/(e^{2u}-1) du.
b = mp.mpf(4)
def phi4(u):
    return u**4*mp.exp(-(u-b)**2)
maxn = min(NMAX, int(mp.exp(b + 14)) + 2)
LHS4 = sum_pp(maxn, lambda n, lp, ln: lp*phi4(ln))
def J0(r):
    return mp.sqrt(mp.pi)/2*mp.exp(r*b + r*r/4)*mp.erfc(-(b + r/2))
def J4(r):
    return mp.diff(J0, r, 4)
A4 = J4(mp.mpf(1))
C4 = mp.quad(lambda u: phi4(u)/(mp.exp(2*u) - 1), [0, 1, 5, mp.inf])
Z4 = mp.fsum(2*mp.re(J4(mp.zetazero(k))) for k in range(1, 81))
print("LHS =", mp.nstr(LHS4, 30))
print("A - Z - C =", mp.nstr(A4 - Z4 - C4, 30))
print("residual =", mp.nstr(LHS4 - (A4 - Z4 - C4), 10))

# ----------------------------------------------------------------------
# 5. Riemann explicit formula for Pi_0(x)
# ----------------------------------------------------------------------
print("\n=== 5. Riemann explicit formula for Pi_0(x) (K=200 zeros) ===")
print("First three zero ordinates:")
for k in range(1, 4):
    print("  gamma_%d = %s" % (k, mp.nstr(mp.im(mp.zetazero(k)), 35)))
Kzeros = 200
zeros = [mp.zetazero(k) for k in range(1, Kzeros + 1)]
def Pi_formula(x, zeros):
    x = mp.mpf(x)
    lx = mp.log(x)
    li = mp.ei(lx)
    S = mp.fsum(2*mp.re(mp.ei(r*lx)) for r in zeros)
    I = mp.quad(lambda t: 1/(t*(t*t - 1)*mp.log(t)), [x, mp.inf])
    return li - S - mp.log(2) + I

def Pi_exact_avg(x):
    # Pi_0(x): average at prime powers; here x integer >=2
    x = int(x)
    val = mp.mpf(0)
    for p in sp.primerange(2, x + 1):
        q = p; m = 1
        while q <= x:
            val += mp.mpf(1)/m
            q *= p; m += 1
    # average over jump at x if x is a prime power
    fac = sp.factorint(x)
    if len(fac) == 1:
        p, e = list(fac.items())[0]
        val -= mp.mpf(1)/(2*e)
    return val

for x in [5, 10, 20, 100]:
    exact = Pi_exact_avg(x)
    approx = Pi_formula(x, zeros)
    print("x=%4d  Pi_0(exact)=%s  formula(K=200)=%s  diff=%s" %
          (x, mp.nstr(exact, 18), mp.nstr(approx, 18), mp.nstr(approx - exact, 8)))
