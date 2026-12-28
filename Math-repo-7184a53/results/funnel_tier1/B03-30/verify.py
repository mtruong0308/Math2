#!/usr/bin/env python3
"""
Deterministic verification for m6 report:
Fractional Weyl calculus on Lambert and Eisenstein series.
Uses sympy for exact symbolic checks and mpmath for high-precision numerical checks.
Ends with ALL CHECKS PASSED if every check succeeds.
"""
import sys
import mpmath as mp
import sympy as sp

mp.mp.dps = 55
CHECKS = 0


def check(name, cond, detail=""):
    global CHECKS
    if not bool(cond):
        print("FAIL:", name, detail)
        sys.exit(1)
    CHECKS += 1
    if detail:
        print(f"[PASS] {name}: {detail}")
    else:
        print(f"[PASS] {name}")


def close(a, b, tol):
    return abs(a - b) < tol


# ----------------------------------------------------------------------
# Precompute divisor counts and divisor-power sums up to NMAX.
# ----------------------------------------------------------------------
NMAX = 30000
R_VALUES = [0, 1, 2, 3, 5, 7]
sig = {r: [mp.mpf(0)] * (NMAX + 1) for r in R_VALUES}
for r in R_VALUES:
    arr = sig[r]
    for a in range(1, NMAX + 1):
        val = mp.mpf(a) ** r
        for mult in range(a, NMAX + 1, a):
            arr[mult] += val
d_arr = sig[0]  # sigma_0(n) = d(n)
# integer copies for exact small q-series checks
sig_int = {r: [0] * (NMAX + 1) for r in [0, 1, 2, 3, 5]}
for r in [0, 1, 2, 3, 5]:
    arr = sig_int[r]
    for a in range(1, NMAX + 1):
        val = a ** r
        for mult in range(a, NMAX + 1, a):
            arr[mult] += val


def sum_L(r, s, t):
    """F_{r,s}(t) = sum sigma_r(n) n^{-s} exp(-nt)."""
    N = int(200.0 / float(t)) + 80
    if N > NMAX:
        N = NMAX
    arr = sig[r]
    return mp.fsum(arr[n] * mp.power(n, -s) * mp.e ** (-n * t) for n in range(1, N + 1))


def sum_L_twisted(t, s, omega, N=None):
    """sum d(n) omega^n n^{-s} exp(-nt)."""
    if N is None:
        N = int(200.0 / float(t)) + 80
        if N > NMAX:
            N = NMAX
    return mp.fsum(d_arr[n] * mp.power(omega, n) * mp.power(n, -s) * mp.e ** (-n * t)
                   for n in range(1, N + 1))


def D_hurwitz(w, m, omega):
    total = mp.mpc(0)
    for a in range(1, m + 1):
        for b in range(1, m + 1):
            total += mp.power(omega, a * b) * mp.zeta(w, mp.mpf(a) / m) * mp.zeta(w, mp.mpf(b) / m)
    return mp.power(m, -2 * w) * total


def CC_coeff(m, omega):
    C0 = mp.mpc(0)
    C1 = mp.mpc(0)
    for a in range(1, m + 1):
        for b in range(1, m + 1):
            wt = mp.power(omega, a * b)
            C0 += wt
            C1 += wt * (-mp.digamma(mp.mpf(a) / m) - mp.digamma(mp.mpf(b) / m) - 2 * mp.log(m))
    return C0 / (m * m), C1 / (m * m)


# ----------------------------------------------------------------------
# 1. Exact special values and basic integral identity
# ----------------------------------------------------------------------
pi = sp.pi
gamma_s = sp.EulerGamma
check("digamma(1) = -gamma", sp.simplify(sp.digamma(1) + gamma_s) == 0)
check("digamma(1/2) = -gamma - 2 log 2",
      sp.simplify(sp.digamma(sp.Rational(1, 2)) + gamma_s + 2 * sp.log(2)) == 0)
check("digamma(3/2) = 2 - gamma - 2 log 2",
      sp.simplify(sp.digamma(sp.Rational(3, 2)) - (2 - gamma_s - 2 * sp.log(2))) == 0)
check("zeta(0) = -1/2", sp.simplify(sp.zeta(0) + sp.Rational(1, 2)) == 0)
check("zeta(-1) = -1/12", sp.simplify(sp.zeta(-1) + sp.Rational(1, 12)) == 0)
check("zeta(-2) = 0", sp.simplify(sp.zeta(-2)) == 0)
check("zeta(-3) = 1/120", sp.simplify(sp.zeta(-3) - sp.Rational(1, 120)) == 0)

# Eigenfunction integral, numerical quadrature at generic parameters
s_q, n_q, t_q = mp.mpf("1.3"), mp.mpf("2.0"), mp.mpf("0.7")
lhs = mp.quad(lambda v: v ** (s_q - 1) * mp.e ** (-n_q * (t_q + v)), [0, mp.inf]) / mp.gamma(s_q)
rhs = mp.power(n_q, -s_q) * mp.e ** (-n_q * t_q)
check("Weyl eigenfunction integral I^s e^{-nt}=n^{-s}e^{-nt}",
      close(lhs, rhs, mp.mpf("1e-35")),
      "error=%s" % mp.nstr(abs(lhs - rhs), 6))

# Lambert series coefficient identity sum_{m>=1} m^r q^m/(1-q^m) = sum sigma_r(n)q^n
q = sp.symbols('q')
for r in [0, 1, 2, 3]:
    Nser = 13
    expr = sum(m ** r * q ** m / (1 - q ** m) for m in range(1, Nser + 1))
    ser = sp.series(expr, q, 0, Nser).removeO()
    poly = sp.Poly(sp.expand(ser), q)
    ok = True
    for nn in range(1, Nser):
        coeff = int(poly.coeff_monomial(q ** nn)) if poly.coeff_monomial(q ** nn) != 0 else 0
        expect = sig_int[r][nn] if r in sig_int else sum(dd ** r for dd in range(1, nn + 1) if nn % dd == 0)
        if coeff != expect:
            ok = False
            break
    check(f"Lambert coefficient identity for r={r} to q^{Nser-1}", ok)

# ----------------------------------------------------------------------
# 2. Lambert asymptotic formulas (Theorems 3.1, 3.2, 3.4)
# ----------------------------------------------------------------------
def asym_lam_generic(t, s, K):
    main = mp.gamma(1 - s) * t ** (s - 1) * (mp.log(1 / t) + 2 * mp.euler + mp.digamma(1 - s))
    ser = mp.fsum((-1) ** k / mp.factorial(k) * mp.zeta(s - k) ** 2 * t ** k for k in range(K))
    return main + ser


s_half = mp.mpf("0.5")
for t in [mp.mpf("0.02"), mp.mpf("0.01")]:
    val = sum_L(0, s_half, t)
    asy = asym_lam_generic(t, s_half, 4)
    check(f"Lambert generic asympt s=1/2 at t={t}",
          close(val, asy, mp.mpf("1e-11")),
          "absdiff=%s" % mp.nstr(abs(val - asy), 6))

# explicit s=1/2 digamma form
t = mp.mpf("0.02")
val = sum_L(0, s_half, t)
asy = (mp.sqrt(mp.pi) * t ** (-mp.mpf(1) / 2) *
       (mp.log(1 / t) + mp.euler - 2 * mp.log(2))
       + mp.fsum((-1) ** k / mp.factorial(k) * mp.zeta(mp.mpf(1) / 2 - k) ** 2 * t ** k
                 for k in range(4)))
check("Lambert s=1/2 explicit digamma form", close(val, asy, mp.mpf("1e-11")),
      "absdiff=%s" % mp.nstr(abs(val - asy), 6))

# complex s
s_c = mp.mpc("0.3", "0.6")
t = mp.mpf("0.01")
val = sum_L(0, s_c, t)
asy = asym_lam_generic(t, s_c, 7)
check("Lambert generic asympt complex s=0.3+0.6i",
      close(val, asy, mp.mpf("1e-17")),
      "absdiff=%s" % mp.nstr(abs(val - asy), 6))

# resonance s=1 and s=2
g1 = mp.stieltjes(1)
for m_int in [1, 2]:
    r0 = m_int - 1
    H = mp.fsum(mp.mpf(1) / j for j in range(1, r0 + 1)) if r0 > 0 else mp.mpf(0)
    H2 = mp.fsum(mp.mpf(1) / j ** 2 for j in range(1, r0 + 1)) if r0 > 0 else mp.mpf(0)
    c_r0 = (-1) ** r0 / mp.factorial(r0)
    for t in [mp.mpf("0.02"), mp.mpf("0.01")]:
        val = sum_L(0, mp.mpf(m_int), t)
        L = mp.log(t)
        triple = c_r0 * t ** r0 * (
            L ** 2 / 2 - (H + mp.euler) * L + H ** 2 / 2 + mp.euler * H
            - mp.euler ** 2 / 2 + H2 / 2 + mp.pi ** 2 / 12 - 2 * g1)
        ser = mp.fsum((-1) ** k / mp.factorial(k) * mp.zeta(m_int - k) ** 2 * t ** k
                      for k in range(8) if k != r0)
        asy = triple + ser
        check(f"Lambert resonance s={m_int} at t={t}",
              close(val, asy, mp.mpf("1e-18")),
              "absdiff=%s" % mp.nstr(abs(val - asy), 6))

# s=0 coefficient checks
check("s=0 expansion k=0 coefficient = 1/4",
      sp.simplify(sp.zeta(0) ** 2 - sp.Rational(1, 4)) == 0)
check("s=0 expansion k=1 coefficient = -1/144",
      sp.simplify(-sp.zeta(-1) ** 2 + sp.Rational(1, 144)) == 0)
check("s=0 expansion k=2 coefficient = 0",
      sp.simplify(sp.Rational(1, 2) * sp.zeta(-2) ** 2) == 0)
check("s=0 expansion k=3 coefficient = -1/86400",
      sp.simplify(-sp.Rational(1, 6) * sp.zeta(-3) ** 2 + sp.Rational(1, 86400)) == 0)

# generalized L_r generic s=1/2
for r in [1, 2, 3]:
    for t in [mp.mpf("0.02"), mp.mpf("0.01")]:
        val = sum_L(r, s_half, t)
        main = (mp.gamma(1 - s_half) * mp.zeta(1 - r) * t ** (s_half - 1)
                + mp.gamma(1 + r - s_half) * mp.zeta(1 + r) * t ** (s_half - 1 - r))
        ser = mp.fsum((-1) ** k / mp.factorial(k) * mp.zeta(s_half - k) * mp.zeta(s_half - k - r) * t ** k
                      for k in range(8))
        asy = main + ser
        check(f"Generalized Lambert r={r}, s=1/2 asympt at t={t}",
              close(val, asy, mp.mpf("1e-17")),
              "absdiff=%s" % mp.nstr(abs(val - asy), 6))

# ----------------------------------------------------------------------
# 3. Exact modular and quasimodular reciprocal laws
# ----------------------------------------------------------------------
# E2 / L1 reciprocity
for t in [mp.mpf("0.2"), mp.mpf("0.5"), mp.mpf("1.0")]:
    t2 = 4 * mp.pi ** 2 / t
    lhs = sum_L(1, 0, t)
    rhs = mp.pi ** 2 / (6 * t ** 2) - 1 / (2 * t) + mp.mpf(1) / 24 - 4 * mp.pi ** 2 / t ** 2 * sum_L(1, 0, t2)
    check(f"E2/L1 exact reciprocity at t={t}",
          close(lhs, rhs, mp.mpf("1e-40")),
          "absdiff=%s" % mp.nstr(abs(lhs - rhs), 6))

# General modular Eisenstein reciprocity for k=2,3,4 (r=3,5,7)
for k, r in [(2, 3), (3, 5), (4, 7)]:
    B2k = sp.bernoulli(2 * k)
    for t in [mp.mpf("0.25"), mp.mpf("0.5")]:
        t2 = 4 * mp.pi ** 2 / t
        lhs = sum_L(r, 0, t)
        term1 = mp.mpf(str((-1) ** (k + 1))) * (2 * mp.pi) ** (2 * k) * mp.mpf(str(B2k)) / (4 * k * t ** (2 * k))
        term2 = mp.mpf(str(B2k)) / (4 * k)
        term3 = mp.mpf(str((-1) ** k)) * (2 * mp.pi) ** (2 * k) / t ** (2 * k) * sum_L(r, 0, t2)
        rhs = term1 + term2 + term3
        check(f"E_{2*k}/L_{2*k-1} exact reciprocity at t={t}",
              close(lhs, rhs, mp.mpf("1e-38")),
              "absdiff=%s" % mp.nstr(abs(lhs - rhs), 6))

# Leading and constant coefficient identities for all k in tested range
for k in [2, 3, 4, 5, 6]:
    lhs_num = mp.gamma(2 * k) * mp.zeta(2 * k)
    rhs_num = mp.mpf((-1) ** (k + 1)) * (2 * mp.pi) ** (2 * k) * mp.mpf(str(sp.bernoulli(2 * k))) / (4 * k)
    check(f"even zeta leading coefficient identity k={k}", close(lhs_num, rhs_num, mp.mpf("1e-45")))
    cst_lhs = mp.zeta(0) * mp.zeta(1 - 2 * k)
    cst_rhs = mp.mpf(str(sp.bernoulli(2 * k))) / (4 * k)
    check(f"constant coefficient identity k={k}", close(cst_lhs, cst_rhs, mp.mpf("1e-45")))

# Exact Bernoulli values used in text
check("B4 = -1/30", sp.bernoulli(4) == sp.Rational(-1, 30))
check("B6 = 1/42", sp.bernoulli(6) == sp.Rational(1, 42))
check("B8 = -1/30", sp.bernoulli(8) == sp.Rational(-1, 30))

# Exact truncation of coefficients for modular r odd at s=0
for r in [3, 5, 7]:
    allzero = all(sp.simplify(sp.zeta(-j) * sp.zeta(-j - r)) == 0 for j in range(1, 16))
    check(f"All power-series coefficients vanish for r={r}, s=0 (j=1..15)", allzero)
check("r=3, s=0, j=0 coefficient = -1/240",
      sp.simplify(sp.zeta(0) * sp.zeta(-3) + sp.Rational(1, 240)) == 0)
check("r=5, s=0, j=0 coefficient = 1/504",
      sp.simplify(sp.zeta(0) * sp.zeta(-5) - sp.Rational(1, 504)) == 0)

# Ramanujan derivative identity D L3 = (E2 E4 - E6)/720, checked through q^15
Nq = 15
# coefficients arrays as exact integers
E2 = [1] + [-24 * sig_int[1][n] for n in range(1, Nq + 1)]
E4 = [1] + [240 * sig_int[3][n] for n in range(1, Nq + 1)]
E6 = [1] + [-504 * sig_int[5][n] for n in range(1, Nq + 1)]
DL3 = [0] + [n * sig_int[3][n] for n in range(1, Nq + 1)]

def conv(A, B, N):
    return [sum(A[j] * B[n - j] for j in range(n + 1)) for n in range(N + 1)]

E2E4 = conv(E2, E4, Nq)
rhs_series = [(E2E4[n] - E6[n]) for n in range(Nq + 1)]
ok = all(rhs_series[n] == 720 * DL3[n] for n in range(Nq + 1))
check("Ramanujan/D L3 identity (E2E4-E6)/720 through q^15", ok)

# ----------------------------------------------------------------------
# 4. Fractional failure at r=3, s=1/2
# ----------------------------------------------------------------------
lead = mp.gamma(mp.mpf(7) / 2) * mp.zeta(4)
lead_closed = mp.pi ** (mp.mpf(9) / 2) / 48
check("r=3,s=1/2 leading coefficient Gamma(7/2)zeta(4)=pi^(9/2)/48",
      close(lead, lead_closed, mp.mpf("1e-45")),
      "value=%s" % mp.nstr(lead, 20))
b0 = mp.zeta(mp.mpf(1) / 2) * mp.zeta(-mp.mpf(5) / 2)
b1 = -mp.zeta(-mp.mpf(1) / 2) * mp.zeta(-mp.mpf(7) / 2)
b2 = mp.zeta(-mp.mpf(3) / 2) * mp.zeta(-mp.mpf(9) / 2) / 2
check("r=3,s=1/2 quoted b0 value", close(b0, mp.mpf("-0.0124377353419438539816901245591"), mp.mpf("1e-25")),
      "b0=%s" % mp.nstr(b0, 12))
check("r=3,s=1/2 quoted b1 value", close(b1, mp.mpf("0.000923225081614459045990134615884"), mp.mpf("1e-25")),
      "b1=%s" % mp.nstr(b1, 12))
check("r=3,s=1/2 quoted b2 value", close(b2, mp.mpf("0.0000393959074709418241599262872811"), mp.mpf("1e-25")),
      "b2=%s" % mp.nstr(b2, 12))

# ----------------------------------------------------------------------
# 5. Twisted root-of-unity results
# ----------------------------------------------------------------------
# D(w,omega) finite Hurwitz formula against direct Dirichlet series
wtest = mp.mpf("5.2")
for m, omega in [(2, mp.mpf(-1)), (3, mp.exp(2 * mp.pi * 1j / 3))]:
    Ddir = mp.fsum(d_arr[n] * mp.power(omega, n) * mp.power(n, -wtest) for n in range(1, NMAX + 1))
    Dh = D_hurwitz(wtest, m, omega)
    check(f"Hurwitz representation D(5.2, omega), m={m}",
          close(Ddir, Dh, mp.mpf("1e-12")),
          "absdiff=%s" % mp.nstr(abs(Ddir - Dh), 6))

# omega = -1 closed form
for wtest in [mp.mpf("3.5"), mp.mpf("4.2")]:
    lhs = D_hurwitz(wtest, 2, mp.mpf(-1))
    rhs = (-1 + 4 * mp.power(2, -wtest) - 2 * mp.power(2, -2 * wtest)) * mp.zeta(wtest) ** 2
    check(f"D(w,-1) closed form at w={wtest}", close(lhs, rhs, mp.mpf("1e-45")),
          "absdiff=%s" % mp.nstr(abs(lhs - rhs), 6))

C0m1, C1m1 = CC_coeff(2, mp.mpf(-1))
check("C0 for omega=-1 is 1/2", close(C0m1, mp.mpf("0.5"), mp.mpf("1e-45")))
check("C1 for omega=-1 is gamma-log2", close(C1m1, mp.euler - mp.log(2), mp.mpf("1e-45")),
      "C1=%s" % mp.nstr(C1m1, 20))
for m in [2, 3, 4, 5]:
    omega = mp.exp(2 * mp.pi * 1j / m)
    C0, C1 = CC_coeff(m, omega)
    check(f"C0=1/m for root of unity order m={m}", close(C0, mp.mpf(1) / m, mp.mpf("1e-45")))

# Twisted asymptotics at omega=-1, s=1/2
for t in [mp.mpf("0.02"), mp.mpf("0.01")]:
    val = sum_L_twisted(t, s_half, mp.mpf(-1))
    C0, C1 = mp.mpf("0.5"), mp.euler - mp.log(2)
    main = mp.gamma(1 - s_half) * t ** (s_half - 1) * (C1 + C0 * (mp.digamma(1 - s_half) - mp.log(t)))
    ser = mp.fsum((-1) ** k / mp.factorial(k) * D_hurwitz(s_half - k, 2, mp.mpf(-1)) * t ** k
                  for k in range(7))
    asy = main + ser
    tol = mp.mpf("1e-14") if t == mp.mpf("0.02") else mp.mpf("1e-17")
    check(f"Twisted omega=-1 asympt s=1/2 at t={t}",
          close(val, asy, tol),
          "absdiff=%s" % mp.nstr(abs(val - asy), 6))

# Twisted asymptotics at a primitive cube root of unity, s=1/2
omega3 = mp.exp(2 * mp.pi * 1j / 3)
C0_3, C1_3 = CC_coeff(3, omega3)
t = mp.mpf("0.02")
val = sum_L_twisted(t, s_half, omega3)
main = mp.gamma(1 - s_half) * t ** (s_half - 1) * (
    C1_3 + C0_3 * (mp.digamma(1 - s_half) - mp.log(t)))
ser = mp.fsum((-1) ** k / mp.factorial(k) * D_hurwitz(s_half - k, 3, omega3) * t ** k
              for k in range(7))
check("Twisted primitive cube-root asympt s=1/2 at t=0.02",
      close(val, main + ser, mp.mpf("1e-12")),
      "absdiff=%s" % mp.nstr(abs(val - (main + ser)), 6))

# Explicit twisted s=1/2 main bracket
t = mp.mpf("0.02")
val = sum_L_twisted(t, s_half, mp.mpf(-1), N=20000)
main_explicit = mp.sqrt(mp.pi) * t ** (-mp.mpf(1) / 2) * (
    mp.euler / 2 - 2 * mp.log(2) - mp.log(t) / 2)
ser = mp.fsum((-1) ** k / mp.factorial(k) * D_hurwitz(s_half - k, 2, mp.mpf(-1)) * t ** k
              for k in range(7))
check("Twisted omega=-1 explicit s=1/2 formula",
      close(val, main_explicit + ser, mp.mpf("1e-14")),
      "absdiff=%s" % mp.nstr(abs(val - (main_explicit + ser)), 6))

# ----------------------------------------------------------------------
print(f"TOTAL CHECKS PASSED: {CHECKS}")
print("ALL CHECKS PASSED")
