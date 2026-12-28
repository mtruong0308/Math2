#!/usr/bin/env python3
"""Deterministic verification for the sharp Renyi concavity threshold on D_5.

Everything numerical is deterministic.  The analytic proof is in report.md;
this script checks symbolic identities, the rigorous rational bracket and
elementary estimates used in the proof, exact rational counterexamples, and
high-precision values of the threshold constant.
"""

from fractions import Fraction
import random

import mpmath as mp
import numpy as np
import sympy as sp

mp.mp.dps = 80

CHECK_COUNT = 0


def check(cond, message):
    global CHECK_COUNT
    CHECK_COUNT += 1
    if not cond:
        raise AssertionError("FAILED: " + message)
    print(f"[OK {CHECK_COUNT:03d}] {message}")


# ---------------------------------------------------------------------------
# Basic functions
# ---------------------------------------------------------------------------

def B5(L):
    x = mp.e ** L
    return 8 * x / (x + 4) ** 2


def psi(L, tau):
    return B5(L) * (mp.cosh(tau * L) - 1)


def dpsi_dL(L, tau):
    x = mp.e ** L
    return B5(L) * (
        (4 - x) / (x + 4) * (mp.cosh(tau * L) - 1)
        + tau * mp.sinh(tau * L)
    )


def d2psi_dL2(L, tau):
    x = mp.e ** L
    b = B5(L)
    r = (4 - x) / (x + 4)
    dr = -8 * x / (x + 4) ** 2
    c = mp.cosh(tau * L) - 1
    s = mp.sinh(tau * L)
    cosh_term = mp.cosh(tau * L)
    return b * (dr * c + r * tau * s + tau ** 2 * cosh_term)


def M_at(tau):
    """Deterministic maximization of L -> psi(L, tau) on [0, 12]."""
    if tau == 0:
        return mp.mpf(0), mp.mpf(0)
    a, b = mp.mpf("0.02"), mp.mpf("12")
    scan = 600
    prev_L = a
    prev_v = dpsi_dL(a, tau)
    bracket = None
    for j in range(1, scan + 1):
        L = a + (b - a) * mp.mpf(j) / scan
        v = dpsi_dL(L, tau)
        if prev_v > 0 and v <= 0:
            bracket = (prev_L, L)
            break
        prev_L, prev_v = L, v
    if bracket is None:
        raise RuntimeError("No maximum bracket found")
    lo, hi = bracket
    flo = dpsi_dL(lo, tau)
    for _ in range(300):
        mid = (lo + hi) / 2
        fm = dpsi_dL(mid, tau)
        if flo * fm <= 0:
            hi = mid
        else:
            lo = mid
            flo = fm
    L_opt = (lo + hi) / 2
    return psi(L_opt, tau), L_opt


def Q_mp(p, alpha):
    return sum(x ** alpha for x in p) * sum(x ** (2 - alpha) for x in p)


# ---------------------------------------------------------------------------
# 1. High-precision endpoint, bracket and sign pattern
# ---------------------------------------------------------------------------

def eq1(L, t):
    return B5(L) * (mp.cosh(t * L) - 1) - t


def eq2(L, t):
    x = mp.e ** L
    return (4 - x) / (x + 4) * (mp.cosh(t * L) - 1) + t * mp.sinh(t * L)


sol = mp.findroot(lambda L, t: (eq1(L, t), eq2(L, t)),
                  (mp.mpf("3.44"), mp.mpf("0.597")))
L_star, tau5 = sol[0], sol[1]
alpha5 = 1 + tau5

check(abs(eq1(L_star, tau5)) < mp.mpf("1e-65"),
      "endpoint scalar equation M_5(tau_5)=tau_5 holds to >60 digits")
check(abs(eq2(L_star, tau5)) < mp.mpf("1e-65"),
      "endpoint stationarity equation holds to >60 digits")
check(L_star > mp.log(4),
      "endpoint maximizer lies in L > log 4")
check(mp.mpf("1e-200") < tau5 < mp.mpf("1"),
      "tau_5 is a genuine root in (0,1)")

check(mp.mpf(1) / 10 < tau5 < mp.mpf(5) / 8,
      "rigorous bracket 1/10 < tau_5 < 5/8")
check(mp.mpf(11) / 10 < alpha5 < mp.mpf(13) / 8,
      "rigorous bracket 11/10 < alpha_5 < 13/8")

M_numeric, L_numeric = M_at(tau5)
check(abs(M_numeric - tau5) < mp.mpf("1e-60"),
      "direct maximization reproduces M_5(tau_5) = tau_5")
check(L_numeric > 0 and d2psi_dL2(L_numeric, tau5) < 0,
      "maximizer is an interior critical point with negative curvature")

for tau_test, expected in [
    (mp.mpf("0.05"), "<"), (mp.mpf("0.10"), "<"),
    (mp.mpf("0.30"), "<"), (mp.mpf("0.55"), "<"),
    (mp.mpf("0.59"), "<"), (mp.mpf("0.60"), ">"),
    (mp.mpf("0.65"), ">"), (mp.mpf("0.80"), ">"),
]:
    val, _ = M_at(tau_test)
    diff = val - tau_test
    if expected == "<":
        check(diff < 0, f"M_5({float(tau_test)}) - tau < 0 (below threshold)")
    else:
        check(diff > 0, f"M_5({float(tau_test)}) - tau > 0 (above threshold)")

# Exact values for display/verification at the equality vector
u_star = mp.e ** L_star
p_star = [u_star / (u_star + 4)] + [1 / (u_star + 4)] * 4
Q_star = Q_mp(p_star, alpha5)
check(abs(Q_star - alpha5) < mp.mpf("1e-60"),
      "equality vector p_* satisfies Q_{alpha_5}(p_*) = alpha_5")
print(f"       tau_5   = {mp.nstr(tau5, 50)}")
print(f"       alpha_5 = {mp.nstr(alpha5, 50)}")
print(f"       L_*     = {mp.nstr(L_star, 50)}")
print(f"       u_*     = {mp.nstr(u_star, 50)}")

# ---------------------------------------------------------------------------
# 2. Elementary estimates used in the analytic proof
# ---------------------------------------------------------------------------

# Trial bound M_5(5/8) > 5/8 at L = 7/2, including rational certification
psi_trial = psi(mp.mpf(7) / 2, mp.mpf(5) / 8)
check(psi_trial > mp.mpf(5) / 8,
      "psi_{5/8}(7/2) > 5/8 numerically")
# Rational bounds: B > 68/361 and cosh(35/16)-1 > 339/100 imply product > 5/8.
lhs = Fraction(68, 361) * Fraction(339, 100)
check(lhs > Fraction(5, 8),
      "rational bound (68/361)*(339/100) > 5/8")

# Small-tau quadratic bound at representative points
for tau_test in [mp.mpf("0.1"), mp.mpf("0.2"), mp.mpf("0.3"),
                 mp.mpf("0.4"), mp.mpf("0.5")]:
    val, _ = M_at(tau_test)
    bound = 64 / mp.e ** 2 * tau_test ** 2
    check(val <= bound + mp.mpf("1e-50"),
          f"M_5({float(tau_test)}) <= (64/e^2)*tau^2")

# Auxiliary inequality cosh(x)-1 <= x on [0, 3/2]
max_gap = mp.mpf(0)
for j in range(0, 301):
    x = mp.mpf(3) / 2 * mp.mpf(j) / 300
    gap = (mp.cosh(x) - 1) - x
    if gap > max_gap:
        max_gap = gap
check(max_gap <= mp.mpf("1e-70"),
      "cosh(x)-1 <= x on a fine grid in [0, 3/2]")

# ---------------------------------------------------------------------------
# 3. Symbolic algebra for branches and Hessian
# ---------------------------------------------------------------------------

u, a, m_sym, k_sym = sp.symbols('u a m k', positive=True)
normal_form_lhs = (m_sym * u * a + k_sym) * (m_sym * u / a + k_sym) - (m_sym * u + k_sym) ** 2
normal_form_rhs = 2 * m_sym * k_sym * u * ((a + 1 / a) / 2 - 1)
check(sp.simplify(normal_form_lhs - normal_form_rhs) == 0,
      "symbolic hyperbolic normal form identity (4.8)")

u_sym = sp.symbols('u', positive=True)
B5_sym = 8 * u_sym / (u_sym + 4) ** 2
branch_exprs = {
    "(1,1)/(2,2)": 2 * u_sym / (u_sym + 1) ** 2,
    "(1,2)": 4 * u_sym / (u_sym + 2) ** 2,
    "(1,3)": 6 * u_sym / (u_sym + 3) ** 2,
    "(2,3)": 12 * u_sym / (2 * u_sym + 3) ** 2,
}
expected_factors = {
    "(1,1)/(2,2)": 6 * u_sym * (u_sym ** 2 - 4),
    "(1,2)": 4 * u_sym * (u_sym ** 2 - 8),
    "(1,3)": 2 * u_sym * (u_sym ** 2 - 12),
    "(2,3)": 20 * u_sym * (u_sym ** 2 - 6),
}
for name, expr in branch_exprs.items():
    diff = sp.together(B5_sym - expr)
    num, den = sp.fraction(diff)
    # Clear the common denominator factors and compare with the stated numerator.
    factored = sp.factor(num)
    check(sp.simplify(factored - expected_factors[name]) == 0,
          f"symbolic comparison B_5 - B_{name} numerator factorization")

# Numerical branch checks on grids
B_funcs = {
    "(1,1)": lambda L: 2 * mp.e ** L / (mp.e ** L + 1) ** 2,
    "(2,2)": lambda L: 2 * mp.e ** L / (mp.e ** L + 1) ** 2,
    "(1,2)": lambda L: 4 * mp.e ** L / (mp.e ** L + 2) ** 2,
    "(1,3)": lambda L: 6 * mp.e ** L / (mp.e ** L + 3) ** 2,
    "(2,3)": lambda L: 12 * mp.e ** L / (2 * mp.e ** L + 3) ** 2,
}
for Lg in ["2", "2.2", "2.5", "3", "4", "6"]:
    Lval = mp.mpf(Lg)
    for name, f in B_funcs.items():
        check(f(Lval) <= B5(Lval) + mp.mpf("1e-70"),
              f"B_{name}({Lg}) <= B_5({Lg})")
for Lg in ["0", "0.5", "1", "1.5", "2"]:
    Lval = mp.mpf(Lg)
    for name, f in B_funcs.items():
        val = f(Lval) * (mp.cosh(mp.mpf(5) / 8 * Lval) - 1)
        check(val <= mp.mpf(5) / 8 + mp.mpf("1e-70"),
              f"branch {name} at L={Lg}, tau=5/8 is <= tau")

# Symbolic Hessian identity in dimension five
p_syms = sp.symbols('p1:6', positive=True)
v_syms = sp.symbols('v1:6', real=True)
alpha_sym = sp.symbols('alpha', positive=True)
q_sym = sum(pi ** alpha_sym for pi in p_syms)
f_sym = sp.log(q_sym)
d2_expr = sum(v_syms[i] * v_syms[j] * sp.diff(f_sym, p_syms[i], p_syms[j])
              for i in range(5) for j in range(5))
formula_expr = (
    alpha_sym * (alpha_sym - 1) / q_sym
    * sum(p_syms[i] ** (alpha_sym - 2) * v_syms[i] ** 2 for i in range(5))
    - alpha_sym ** 2 / q_sym ** 2
    * (sum(p_syms[i] ** (alpha_sym - 1) * v_syms[i] for i in range(5))) ** 2
)
check(sp.simplify(d2_expr - formula_expr) == 0,
      "symbolic Hessian formula (2.1) in dimension five")

# Check the explicit direction identity (2.5) at high precision for several
# sample points, including alpha=2 (beta=0) and alpha>2 (beta<0).
for p_sample in [
    [mp.mpf("1") / 2, mp.mpf("1") / 6, mp.mpf("1") / 6,
     mp.mpf("1") / 12, mp.mpf("1") / 12],
    [mp.mpf("3") / 5, mp.mpf("1") / 5, mp.mpf("1") / 10,
     mp.mpf("1") / 20, mp.mpf("1") / 20],
]:
    for alpha_sample in [mp.mpf("3") / 2, mp.mpf("2"), mp.mpf("5") / 2]:
        beta_sample = 2 - alpha_sample
        qa = sum(x ** alpha_sample for x in p_sample)
        qb = sum(x ** beta_sample for x in p_sample)
        v = [x - x ** beta_sample / qb for x in p_sample]
        # Direct second derivative via directional formula
        term1 = alpha_sample * (alpha_sample - 1) / qa * sum(
            p_sample[i] ** (alpha_sample - 2) * v[i] ** 2 for i in range(5)
        )
        term2 = alpha_sample ** 2 / qa ** 2 * (
            sum(p_sample[i] ** (alpha_sample - 1) * v[i] for i in range(5))
        ) ** 2
        d2 = term1 - term2
        rhs = (
            alpha_sample / (qa ** 2 * qb)
            * (qa - 1 / qb)
            * (alpha_sample - qa * qb)
        )
        check(abs(d2 - rhs) < mp.mpf("1e-65"),
              f"explicit direction identity (2.5) at alpha={float(alpha_sample)}")
        check(abs(sum(v)) < mp.mpf("1e-65"),
              f"explicit direction has sum zero at alpha={float(alpha_sample)}")

# ---------------------------------------------------------------------------
# 4. Exact and rational counterexamples
# ---------------------------------------------------------------------------

# alpha = 2 exact rational example
p2 = [Fraction(21, 25)] + [Fraction(1, 25)] * 4
q2 = sum(x ** 2 for x in p2)
q0 = 5
Q2 = q2 * q0
check(Q2 == Fraction(89, 25),
      "exact rational value Q_2(21/25,1/25^4) = 89/25")
check(Q2 > 2, "Q_2(p^(2)) = 89/25 > 2")


def kth_root_lower(x, k, scale=25):
    """Return a rational t/10^scale with t^k <= x for positive Fraction x."""
    assert x > 0
    n, d = x.numerator, x.denominator
    S = 10 ** scale
    target = n * S ** k
    lo, hi = 0, 1
    while hi ** k * d <= target:
        hi *= 2
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if mid ** k * d <= target:
            lo = mid
        else:
            hi = mid
    return Fraction(lo, S)


# alpha = 5/3 = 1 + 2/3, beta = 1/3, p=(8/9,1/36^4)
p_53 = [Fraction(8, 9)] + [Fraction(1, 36)] * 4
lb_q53 = sum(kth_root_lower(x ** 5, 3) for x in p_53)
lb_q13 = sum(kth_root_lower(x, 3) for x in p_53)
lb_Q = lb_q53 * lb_q13
check(lb_Q > Fraction(5, 3),
      "rational cube-root bound certifies Q_{5/3}(8/9,1/36^4) > 5/3")
print(f"       certified lower bound Q_(5/3) > {float(lb_Q):.12f} > {5/3:.12f}")

# High-precision direct check of the same example
p_53_mp = [mp.mpf(8) / 9] + [mp.mpf(1) / 36] * 4
Q_53_mp = Q_mp(p_53_mp, mp.mpf(5) / 3)
check(Q_53_mp > mp.mpf(5) / 3,
      "high-precision Q_{5/3} exceeds 5/3")
print(f"       Q_(5/3)(p) = {mp.nstr(Q_53_mp, 25)}")

# alpha > 2 boundary family check
eps = mp.mpf("1e-4")
p_eps = [1 - 4 * eps, eps, eps, eps, eps]
alpha_hi = mp.mpf("5") / 2
Q_hi = Q_mp(p_eps, alpha_hi)
check(Q_hi > alpha_hi,
      "boundary family p^(epsilon) gives Q_{5/2}(p) > 5/2")

# ---------------------------------------------------------------------------
# 5. Diagnostic random density-matrix checks below the threshold
# ---------------------------------------------------------------------------

rng = np.random.default_rng(20251227)


def random_dm(n=5):
    A = rng.standard_normal((n, n)) + 1j * rng.standard_normal((n, n))
    M = A @ A.conj().T
    return M / np.trace(M).real


def S_np(rho, alpha):
    ev = np.linalg.eigvalsh(rho)
    ev = np.maximum(ev, 1e-300)
    return np.log(np.sum(ev ** alpha)) / (1 - alpha)


slacks = []
for _ in range(12):
    rho = random_dm()
    sigma = random_dm()
    for t in (0.25, 0.5, 0.75):
        for alpha_test in (1.2, 1.5, 1.59):
            s = (S_np((1 - t) * rho + t * sigma, alpha_test)
                 - (1 - t) * S_np(rho, alpha_test)
                 - t * S_np(sigma, alpha_test))
            slacks.append(float(s))
check(min(slacks) > 1e-4,
      "diagnostic random concavity slacks positive for orders 1.2,1.5,1.59")

# Diagonal explicit violation above threshold: p rational near p*, alpha=1.7
p_above = [Fraction(8863, 10000)] + [Fraction(1137, 40000)] * 4
check(sum(p_above) == 1, "rational vector above threshold sums to one")
p_above_mp = [mp.mpf(x.numerator) / x.denominator for x in p_above]
Q_above = Q_mp(p_above_mp, mp.mpf("1.7"))
check(Q_above > mp.mpf("1.7"),
      "rational diagonal vector violates Q_alpha <= alpha at alpha=1.7")

print(f"\nAll {CHECK_COUNT} verifications completed.")
print("ALL CHECKS PASSED")
