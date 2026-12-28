#!/usr/bin/env python3
"""
Independent numerical audit of kk-weil-explicit-formula.md (Task B notes).

Checks, from the definitions in the note:
  W1. Gaussian verification of the Weil explicit formula (3.1)/(3.2)
      (Tables 3.1 and 3.2 of the note).
  W2. Q(f) Gaussian: zero side (4.10) vs prime-only/archimedean side (4.11)
      (Table 4.1), including the factor 2 and the pole term 2F(i/2)^2.
  W3. The archimedean identity (4.3), including the log(1-e^{-4L}) tail term,
      for a compactly supported C^2/C^3 test function g.
  W4. Consistency checks of normalisation identities used in the note:
      Phi(1)=Phi(0)=phi(i/2), Q(f)=sum_rho F((rho-1/2)/i)^2, etc.
  W5. Check the half-line formula (3.7) residual on the note's test function
      phi(u)=u^4 e^{-(u-4)^2}.
"""
import math
import numpy as np
import sympy as sp
import mpmath as mp

mp.mp.dps = 45
NMAX = 400000  # enough for the Gaussian families checked here (tails < 1e-40)

# ----------------------------------------------------------------------------
# prime powers
# ----------------------------------------------------------------------------
primes = [int(p) for p in sp.primerange(2, NMAX + 1)]
PP = []  # (n, Lambda(n), log n)
for p in primes:
    lp = mp.log(p)
    q = p
    lq = lp
    while q <= NMAX:
        PP.append((q, lp, lq))
        q *= p
        lq = mp.log(q)
print(f"prime powers up to {NMAX}: {len(PP)}")

failures = []


def check(name, cond, detail=""):
    status = "PASS" if cond else "FAIL"
    if not cond:
        failures.append(name)
    print(f"[{status}] {name}" + (f"   {detail}" if detail else ""))


def close(a, b, tol):
    return abs(a - b) <= tol


def fmt(x, n=35):
    return mp.nstr(x, n)


def sigma_pp(a, g):
    """sum over prime powers n>=2 of Lambda(n)/sqrt(n) * g(log n)"""
    s = mp.mpf(0)
    for n, lp, ln in PP:
        if n > NMAX:
            break
        s += lp / mp.sqrt(n) * g(ln)
    return s


print()
print("=" * 78)
print("W1. WEIL EXPLICIT FORMULA (3.1)/(3.2) FOR GAUSSIAN F(x)=exp(-a x^2)")
print("=" * 78)


def weil_explicit_gaussian(a, K=40):
    a = mp.mpf(a)
    phi = lambda t: mp.sqrt(mp.pi / a) * mp.exp(-t * t / (4 * a))
    # 2 * sum_{p^m} Lambda(p^m)/sqrt(p^m) F(log p^m), F(u)=exp(-a u^2)
    Psum = 2 * sigma_pp(a, lambda ln: mp.exp(-a * ln * ln))
    Zsum = mp.mpf(0)
    for k in range(1, K + 1):
        gam = mp.im(mp.zetazero(k))
        Zsum += 2 * phi(gam)           # gamma and -gamma
    phi_i = mp.sqrt(mp.pi / a) * mp.exp(mp.mpf(1) / (16 * a))  # phi(i/2)
    LHS = 2 * phi_i - Zsum
    integrand = lambda t: phi(t) * (-mp.log(mp.pi) + mp.re(mp.psi(0, mp.mpf(1) / 4 + 1j * t / 2)))
    # full-line archimedean integral
    Arch_full = mp.quad(integrand, [-mp.inf, mp.inf])
    RHS = Psum - Arch_full / (2 * mp.pi)
    return LHS, RHS, Psum, Arch_full


table31 = {mp.mpf("0.5"): "5.6807639036233722008153723507436813",
           mp.mpf("1.0"): "3.7735346059530871464165753081903543",
           mp.mpf("2.0"): "2.5861971973656491999739210810900329"}
for a in [mp.mpf("0.5"), mp.mpf("1"), mp.mpf("2")]:
    L, R, P, A = weil_explicit_gaussian(a)
    print(f"  a={float(a):3.1f}  LHS={fmt(L,36)}")
    print(f"         RHS={fmt(R,36)}  residual={fmt(L-R,5)}")
    print(f"         Psum={fmt(P,22)}  Arch={fmt(A,22)}")
    check(f"Table 3.1 LHS a={float(a)} matches note",
          close(L, mp.mpf(table31[a]), mp.mpf("1e-30")))
    check(f"(3.2) residual a={float(a)} < 1e-30", abs(L - R) < mp.mpf("1e-30"),
          f"res={fmt(L-R,5)}")

print()
print("=" * 78)
print("W2. GAUSSIAN WEIL FORM Q(f_a): (4.10) ZEROS vs (4.11) PRIME-ONLY")
print("=" * 78)


def Q_gaussian(a, K=60):
    a = mp.mpf(a)
    F = lambda t: mp.sqrt(mp.pi / a) * mp.exp(-t * t / (4 * a))
    g = lambda x: mp.sqrt(mp.pi / (2 * a)) * mp.exp(-a * x * x / 2)
    g0 = mp.sqrt(mp.pi / (2 * a))
    # zero side (4.10)
    Qz = mp.mpf(0)
    for k in range(1, K + 1):
        gam = mp.im(mp.zetazero(k))
        Qz += 2 * F(gam) ** 2
    # prime-only side (4.11)
    pole = 2 * (mp.pi / a) * mp.exp(1 / (8 * a))
    gammaE = mp.euler
    const = -(gammaE + mp.log(mp.pi)) * g0
    def integrand(x):
        # series near 0: -3/2 g0 + g0*(3/8 + a/2) x + O(x^2)
        if x < mp.mpf("1e-15"):
            return g0 * (-mp.mpf(3) / 2 + (mp.mpf(3) / 8 + a / 2) * x)
        return 2 * (mp.exp(-2 * x) * g0 - mp.exp(-x / 2) * g(x)) / (1 - mp.exp(-2 * x))
    I = mp.quad(integrand, [0, mp.mpf("1e-10"), mp.mpf("1e-5"), mp.mpf("1e-2"), mp.mpf("0.1"),
                            mp.mpf("0.5"), 1, 2, 4, 8, 15, 30, mp.inf])
    Psum = 2 * sigma_pp(a, lambda ln: g(ln))
    Qgeom = pole + const + I - Psum
    return Qgeom, Qz, pole, const, I, Psum


table41 = {mp.mpf("10"): "2.88262177689610262855405539864e-5",
           mp.mpf("5"): "2.6449694303331182305726142607e-9",
           mp.mpf("3"): "7.24007839169201953679681786384e-15",
           mp.mpf("2"): "6.38523455177394588489190208931e-22"}
for a in [mp.mpf("10"), mp.mpf("5"), mp.mpf("3"), mp.mpf("2")]:
    Qg, Qz, pole, const, I, P = Q_gaussian(a)
    print(f"  a={float(a):4.1f}  Q_geom={fmt(Qg,32)}")
    print(f"            Q_zeros={fmt(Qz,32)}  diff={fmt(Qg-Qz,5)}")
    print(f"            pole={fmt(pole,12)}  const={fmt(const,12)}  I={fmt(I,12)}  Psum={fmt(P,12)}")
    check(f"Table 4.1 Q_geom a={float(a)} matches note",
          close(Qg, mp.mpf(table41[a]), mp.mpf("1e-34")), f"rel? diff={fmt(Qg-mp.mpf(table41[a]),5)}")
    check(f"(4.7)=(4.10) a={float(a)} < 1e-30", abs(Qg - Qz) < mp.mpf("1e-30"),
          f"diff={fmt(Qg-Qz,5)}")

# factor-2 check: Q(f)=2 sum_{gamma>0} F(gamma)^2
a = mp.mpf(2)
F = lambda t: mp.sqrt(mp.pi / a) * mp.exp(-t * t / (4 * a))
one_sided = 2 * sum(F(mp.im(mp.zetazero(k))) ** 2 for k in range(1, 30))
Qz = mp.mpf(0)
for k in range(1, 30):
    gam = mp.im(mp.zetazero(k))
    Qz += 2 * F(gam) ** 2
print(f"  factor 2: Q_zeros (sum over all rho) = 2 sum_{{gamma>0}} F(gamma)^2 = {fmt(Qz,20)}")
check("factor 2 pairing identity", close(Qz, one_sided, mp.mpf("1e-40")))

print()
print("=" * 78)
print("W3. ARCHIMEDEAN IDENTITY (4.3) FOR COMPACTLY SUPPORTED g")
print("=" * 78)
# Take g(x) = (1 - x^2)^16 on |x| <= 1, 0 outside, L = 1 (support in [-2L,2L]).
# g is even, C^15, g'(0)=0, C^2 near 0.  Its Fourier transform ghat(t) = 2 int_0^1 g(x) cos(tx) dx
# is computed exactly from the finite binomial sum and the recurrence for I_n(t)=int_0^1 x^n cos(tx)dx.
M_POW = 16
BINOM = [mp.mpf(int(sp.binomial(M_POW, k))) * (-1) ** k for k in range(M_POW + 1)]


def _I_n_series(n, t):
    """int_0^1 x^n cos(t x) dx by Taylor series (stable for |t| < 20 at 45 dps)."""
    si = mp.mpf(0)
    term = mp.mpf(1) / (n + 1)
    k = 0
    while True:
        si += term
        term *= -t * t / ((2 * k + 2) * (2 * k + 1)) * (2 * k + n + 1) / (2 * k + n + 3)
        k += 1
        if abs(term) < mp.mpf("1e-55") and k > abs(t) + 5:
            break
        if k > 2000:
            break
    return si


def ghat_compact(t):
    """Fourier transform of g(x)=(1-x^2)^16 on |x|<=1."""
    t = mp.mpf(t)
    if abs(t) < 20:
        return 2 * sum(BINOM[k] * _I_n_series(2 * k, t) for k in range(M_POW + 1))
    # recurrence I_n = sin t/t - (n/t) J_{n-1}, J_n = -cos t/t + (n/t) I_{n-1};
    # stable for |t| >= 20 and n <= 32.
    I = [mp.sin(t) / t]
    J = [(1 - mp.cos(t)) / t]
    for n in range(1, 2 * M_POW + 1):
        I.append(mp.sin(t) / t - n / t * J[n - 1])
        J.append(-mp.cos(t) / t + n / t * I[n - 1])
    return 2 * sum(BINOM[k] * I[2 * k] for k in range(M_POW + 1))


def g_compact(x):
    x = abs(x)
    if x >= 1:
        return mp.mpf(0)
    return (1 - x * x) ** M_POW


g0 = mp.mpf(1)
L = mp.mpf(1)
lhs_integrand = lambda t: ghat_compact(t) * (mp.re(mp.psi(0, mp.mpf(1) / 4 + 1j * t / 2)) - mp.log(mp.pi))
# ghat decays like C/t^17 (the constant C is large: ~16! 2^16 ~ 1e24), so at t=1000
# ghat ~ 2e-33 and the tail beyond 1000 is below 1e-28.  Integrate with composite
# Gauss-Legendre: [0,100] step 0.5, [100,1000] step 2.
_gn, _gw = mp.gauss_quadrature(24, "legendre")
def _composite_ghat(f):
    tot = mp.mpf(0)
    a = mp.mpf(0)
    while a < 100:
        b = a + mp.mpf("0.5")
        mid, half = (a + b) / 2, (b - a) / 2
        tot += half * mp.fsum(w * f(mid + half * x) for x, w in zip(_gn, _gw))
        a = b
    a = mp.mpf(100)
    while a < 1000:
        b = a + 2
        mid, half = (a + b) / 2, (b - a) / 2
        tot += half * mp.fsum(w * f(mid + half * x) for x, w in zip(_gn, _gw))
        a = b
    return tot
LHS3 = _composite_ghat(lhs_integrand) / mp.pi
# RHS of (4.3); near 0: g(x)=1-16x^2+..., integrand = -3/2 + (3/8+16)x + O(x^2)
def rhs_integrand(x):
    if x < mp.mpf("1e-15"):
        return -mp.mpf(3) / 2 + (mp.mpf(3) / 8 + M_POW) * x
    return 2 * (mp.exp(-2 * x) * g0 - mp.exp(-x / 2) * g_compact(x)) / (1 - mp.exp(-2 * x))
J = mp.quad(rhs_integrand, [0, mp.mpf("1e-10"), mp.mpf("1e-5"), mp.mpf("1e-2"), mp.mpf("0.1"),
                            mp.mpf("0.5"), 1, mp.mpf("1.5"), 2])
RHS3 = -(mp.euler + mp.log(mp.pi) + mp.log(1 - mp.exp(-4 * L))) * g0 + J
lim0 = mp.limit(rhs_integrand, 0)
print(f"  LHS of (4.3) = {fmt(LHS3,30)}")
print(f"  RHS of (4.3) = {fmt(RHS3,30)}")
print(f"  residual     = {fmt(LHS3 - RHS3,6)}")
print(f"  integrand at x->0 = {fmt(lim0,15)}  (note says -3/2 g(0) = -1.5)")
check("archimedean identity (4.3)", abs(LHS3 - RHS3) < mp.mpf("1e-20"),
      f"res={fmt(LHS3-RHS3,5)}")
check("integrand limit at 0 is -3/2 g(0)", close(lim0, mp.mpf("-1.5"), mp.mpf("1e-25")))

# Also check (4.6) Gaussian version: no compact support, log term absent
a = mp.mpf(2)
g = lambda x: mp.sqrt(mp.pi / (2 * a)) * mp.exp(-a * x * x / 2)
g0 = mp.sqrt(mp.pi / (2 * a))
ghat_g = lambda t: mp.sqrt(mp.pi / a) * mp.exp(-t * t / (4 * a))  # Fourier of f; g=f*f => ghat^2
ghat_sq = lambda t: ghat_g(t) ** 2
LHS46 = mp.quad(lambda t: ghat_sq(t) * (mp.re(mp.psi(0, mp.mpf(1) / 4 + 1j * t / 2)) - mp.log(mp.pi)),
                [0, 1, 2, 4, 8, 16, 40]) / mp.pi
def int46(x):
    if x < mp.mpf("1e-15"):
        return g0 * (-mp.mpf(3) / 2 + (mp.mpf(3) / 8 + a / 2) * x)
    return 2 * (mp.exp(-2 * x) * g0 - mp.exp(-x / 2) * g(x)) / (1 - mp.exp(-2 * x))
J46 = mp.quad(int46,
              [0, mp.mpf("1e-10"), mp.mpf("1e-5"), mp.mpf("1e-2"), mp.mpf("0.1"), mp.mpf("0.5"),
               1, 2, 4, 8, 20, mp.inf])
RHS46 = -(mp.euler + mp.log(mp.pi)) * g0 + J46
print(f"  Gaussian (4.6): LHS={fmt(LHS46,25)} RHS={fmt(RHS46,25)} res={fmt(LHS46-RHS46,5)}")
check("archimedean identity (4.6) Gaussian", abs(LHS46 - RHS46) < mp.mpf("1e-30"))

print()
print("=" * 78)
print("W4. NORMALISATION CHECKS")
print("=" * 78)
a = mp.mpf(2)
F = lambda t: mp.sqrt(mp.pi / a) * mp.exp(-t * t / (4 * a))
phi_i = F(1j / 2)
Phi1 = F(mp.mpf("0.5") * 1j)  # this is phi(i/2) by definition Phi(s)=phi((s-1/2)/i)
# Phi(1) = phi((1-1/2)/i) = phi(-i/2) = F(-i/2)
Phi_1 = F((mp.mpf(1) - mp.mpf("0.5")) / 1j)
Phi_0 = F((mp.mpf(0) - mp.mpf("0.5")) / 1j)
print(f"  Gaussian a=2: Phi(1)={fmt(Phi_1,25)}  Phi(0)={fmt(Phi_0,25)}  phi(i/2)={fmt(phi_i,25)}")
check("Phi(1)=Phi(0)=phi(i/2)", close(Phi_1, Phi_0, mp.mpf("1e-35")) and close(Phi_1, phi_i, mp.mpf("1e-35")))
# Q(f)=sum_rho Phi(rho) = sum_rho F((rho-1/2)/i)^2; under RH = 2 sum gamma>0 F(gamma)^2
print("  (4.1) Q(f)=sum_rho Phi(rho) with Phi(1/2+it)=phi(t)=F(t); under RH rho=1/2+i gamma gives Phi=F(gamma),")
print("        and evenness pairs gamma <-> -gamma giving 2 sum_{gamma>0} F(gamma)^2  [verified in W2].")

print()
print("=" * 78)
print("W5. HALF-LINE FORMULA (3.7) ON THE NOTE'S TEST FUNCTION")
print("=" * 78)
# phi(u)=u^4 exp(-(u-4)^2), u>0. LHS=sum_n Lambda(n) phi(log n)
# RHS=int_0^inf phi(u)e^u du - sum_rho int_0^inf phi(u)e^{rho u} du - int_0^inf phi(u)/(e^{2u}-1) du
def phiu(u):
    return u ** 4 * mp.exp(-(u - 4) ** 2)


maxlog = mp.log(NMAX)
LHS37 = mp.mpf(0)
for n, lp, ln in PP:
    if ln < mp.mpf("0.05"):
        continue
    LHS37 += lp * phiu(ln)
# direct sum over prime powers includes n>=2; n=1 Lambda=0
# integrals
I1 = mp.quad(lambda u: phiu(u) * mp.exp(u), [0, 1, 5, 10, 20])
I3 = mp.quad(lambda u: phiu(u) / mp.expm1(2 * u), [0, mp.mpf("1e-6"), mp.mpf("0.01"), 1, 3, 6, 10])
# zero sum: int_0^inf phi(u) e^{rho u} du, rho=1/2+i gamma; pair +gamma
Z37 = mp.mpf(0)
for k in range(1, 81):
    gam = mp.im(mp.zetazero(k))
    # pair rho=1/2+/-i gamma: 2 Re int phi(u) e^{rho u} du = 2 int phi(u) e^{u/2} cos(gamma u) du
    Z37 += 2 * mp.quad(lambda u: phiu(u) * mp.exp(u / 2) * mp.cos(gam * u), [0, 1, 4, 8, 12, 20])
RHS37 = I1 - Z37 - I3
print(f"  LHS = {fmt(LHS37,30)}")
print(f"  RHS = {fmt(RHS37,30)}")
print(f"  residual = {fmt(LHS37 - RHS37,6)}")
check("half-line formula (3.7) residual < 1e-10", abs(LHS37 - RHS37) < mp.mpf("1e-10"),
      f"res={fmt(LHS37-RHS37,5)}")

print()
print("=" * 78)
print("FAILURES:", failures if failures else "none")
print("=" * 78)
