#!/usr/bin/env python3
"""Deterministic verification of all symbolic identities and numerical constants
stated in report.md for member m7 (packet P6).

Uses mpmath at 60 decimal digits for numerical checks and sympy for exact
rational/low-order coefficient checks.  No randomness is used.
"""
import math
import sys
from fractions import Fraction

import mpmath as mp
import sympy as sp

mp.mp.dps = 60

PASS_COUNT = 0


def check(name, lhs, rhs, tol=mp.mpf('1e-35')):
    global PASS_COUNT
    lhs = mp.mpc(lhs)
    rhs = mp.mpc(rhs)
    diff = abs(lhs - rhs)
    scale = max(mp.mpf(1), abs(lhs), abs(rhs))
    if diff > tol * scale:
        print(f"FAIL: {name}\n  lhs={lhs}\n  rhs={rhs}\n  diff={diff}")
        raise SystemExit(1)
    PASS_COUNT += 1
    print(f"PASS [{PASS_COUNT:02d}]: {name}")


def check_true(name, cond):
    global PASS_COUNT
    if not cond:
        print(f"FAIL: {name}")
        raise SystemExit(1)
    PASS_COUNT += 1
    print(f"PASS [{PASS_COUNT:02d}]: {name}")


def a_s(s):
    return 2**s * mp.gamma((1 + s) / 2) / (mp.sqrt(mp.pi) * abs(mp.gamma(-s / 2)))


def a_s_alt(s):
    return s * 2**(s - 1) * mp.gamma((1 + s) / 2) / (
        mp.sqrt(mp.pi) * mp.gamma(1 - s / 2)
    )


# ---------------------------------------------------------------------------
# 1. Riesz fractional-Laplacian constant and kernel
# ---------------------------------------------------------------------------
print("== 1. Riesz constant, periodic kernel, and s=1 kernel ==")

for sv in ['0.25', '0.5', '0.7', '1', '1.4', '1.8']:
    s = mp.mpf(sv)
    check(f"a_s two Gamma expressions, s={sv}", a_s(s), a_s_alt(s), mp.mpf('1e-50'))

check("a_1 = 1/pi", a_s(mp.mpf(1)), 1 / mp.pi)
check("a_(1/2) closed form", a_s(mp.mpf('0.5')),
      1 / (2 * mp.sqrt(2 * mp.pi)))

# The s=1 periodic kernel K_1(z)=sum_{k in Z}|z+k|^{-2}=pi^2 csc^2(pi z).
z = mp.mpf('0.13')
direct_K1 = mp.nsum(lambda k: abs(k + z)**(-2), [-mp.inf, mp.inf])
check("K_1(z) = pi^2 csc^2(pi z)", direct_K1,
      mp.pi**2 / mp.sin(mp.pi * z)**2, mp.mpf('1e-40'))

# At z=1/2, K_s(1/2)=2*zeta(1+s,1/2)=2(2^(1+s)-1)zeta(1+s).
for sv in ['0.5', '1', '1.5']:
    s = mp.mpf(sv)
    w = 1 + s
    check(f"K_s(1/2) Hurwitz closed form, s={sv}",
          mp.zeta(w, mp.mpf('0.5')) + mp.zeta(w, mp.mpf('0.5')),
          2 * (2**w - 1) * mp.zeta(w))

# Rational z=2/5 at s=2 (absolutely convergent kernel sum).
zrat = mp.mpf(2) / 5
direct_Krat = mp.nsum(lambda k: abs(k + zrat)**(-3), [-mp.inf, mp.inf])
check("K_2(2/5) Hurwitz formula",
      direct_Krat, mp.zeta(3, zrat) + mp.zeta(3, 1 - zrat),
      mp.mpf('1e-40'))

# Fourier-mode multiplier at s=1: pi * int_T (1-cos 2pi u)/sin^2(pi u) du = 2pi.
mode_integral = mp.pi * mp.quad(
    lambda u: 2 if abs(u) < mp.mpf('1e-50') else
    (1 - mp.cos(2 * mp.pi * u)) / mp.sin(mp.pi * u)**2,
    [-mp.mpf('0.5'), mp.mpf('0.5')]
)
check("L_1 multiplier on e^{2 pi i x} equals 2pi", mode_integral, 2 * mp.pi,
      mp.mpf('1e-45'))


# ---------------------------------------------------------------------------
# 2. Poisson representation and fractional Laplacian of theta
# ---------------------------------------------------------------------------
print("== 2. Theta Poisson identity and fractional theta ==")


def theta_original(x, t, N=80):
    return mp.nsum(lambda n: mp.e**(-mp.pi * t * (x + n)**2), [-N, N])


def theta_dual(x, t, N=80):
    return t**mp.mpf('-0.5') * mp.nsum(
        lambda m: mp.e**(-mp.pi * m * m / t) * mp.e**(2j * mp.pi * m * x),
        [-N, N]
    )


x = mp.mpf('0.13')
t = mp.mpf('0.7')
check("Poisson theta identity", theta_original(x, t), theta_dual(x, t),
      mp.mpf('1e-50'))

# s=2: L_2 theta = -d_x^2 theta.
x2 = mp.mpf('0.23')
t2 = mp.mpf('0.8')
s = mp.mpf('2')
L2_series = (2 * mp.pi)**2 * t2**mp.mpf('-0.5') * mp.nsum(
    lambda m: m**2 * mp.e**(-mp.pi * m * m / t2) * mp.e**(2j * mp.pi * m * x2),
    [-50, 50]
)
minus_second = -mp.diff(lambda xx: theta_dual(xx, t2, 50), x2, 2)
check("L_2 theta = -theta_xx at sample point", L2_series, minus_second,
      mp.mpf('1e-35'))


# ---------------------------------------------------------------------------
# 3. Balakrishnan formula and heat-smoothed theta
# ---------------------------------------------------------------------------
print("== 3. Balakrishnan formula and heat-smoothed theta ==")


def fractional_theta_series(s, x, t, N=70):
    return (2 * mp.pi)**s * t**mp.mpf('-0.5') * mp.nsum(
        lambda m: (2 * m**s * mp.e**(-mp.pi * m * m / t)
                   * mp.cos(2 * mp.pi * m * x)),
        [1, N]
    )


def heat_smoothed_theta_dual(u, x, t, N=60):
    return t**mp.mpf('-0.5') * mp.nsum(
        lambda m: mp.e**(-mp.pi * m * m * (1 / t + 4 * mp.pi * u))
        * mp.e**(2j * mp.pi * m * x),
        [-N, N]
    )


def heat_smoothed_theta_poisson(u, x, t, N=70):
    pref = (1 + 4 * mp.pi * u * t)**mp.mpf('-0.5')
    return pref * mp.nsum(
        lambda n: mp.e**(-mp.pi * t * (x + n)**2 / (1 + 4 * mp.pi * u * t)),
        [-N, N]
    )


u0 = mp.mpf('0.3')
check("two formulas for e^{-u A} theta", heat_smoothed_theta_dual(u0, x2, t2),
      heat_smoothed_theta_poisson(u0, x2, t2), mp.mpf('1e-50'))

# Balakrishnan integral versus spectral fractional theta.
s_bal = mp.mpf('0.7')
beta = s_bal / 2
coef = beta / mp.gamma(1 - beta)
th0 = theta_dual(x2, t2)


def bal_integrand(u):
    return (th0 - heat_smoothed_theta_dual(u, x2, t2)) * u**(-1 - beta)


I_low = mp.quad(bal_integrand, [0, 1])
I_high = mp.quad(bal_integrand, [1, mp.inf])
bal_value = coef * (I_low + I_high)
spec_value = fractional_theta_series(s_bal, x2, t2)
check("Balakrishnan integral = spectral L_s theta", bal_value, spec_value,
      mp.mpf('1e-14'))


# ---------------------------------------------------------------------------
# 4. Fractional heat kernels, critical s=1, coth, Lambert, partial theta
# ---------------------------------------------------------------------------
print("== 4. Fractional heat kernels and critical s=1 identities ==")

v = mp.mpf('0.3')
a = mp.mpf('0.17')
lhs = mp.nsum(lambda n: v / (mp.pi * (v * v + (n + a)**2)), [-mp.inf, mp.inf])
rhs_closed = mp.sinh(2 * mp.pi * v) / (mp.cosh(2 * mp.pi * v) - mp.cos(2 * mp.pi * a))
rhs_lambert = 1 + 2 * mp.nsum(
    lambda m: mp.e**(-2 * mp.pi * v * m) * mp.cos(2 * mp.pi * m * a),
    [1, mp.inf]
)
check("twisted Cauchy periodization: closed form", lhs, rhs_closed, mp.mpf('1e-45'))
check("twisted Cauchy periodization: Fourier/Lambert form", lhs, rhs_lambert,
      mp.mpf('1e-45'))

lhs0 = mp.nsum(lambda n: v / (mp.pi * (v * v + n * n)), [-mp.inf, mp.inf])
check("s=1 coth identity at a=0", lhs0, mp.coth(mp.pi * v), mp.mpf('1e-50'))

# Fractional heat kernel periodization for s=2 and relation to theta.
v2 = mp.mpf('0.13')
x3 = mp.mpf('0.23')
t_from_v = 1 / (4 * mp.pi * v2)
P_v2 = 1 + 2 * mp.nsum(lambda m: mp.e**(-v2 * (2 * mp.pi * m)**2)
                       * mp.cos(2 * mp.pi * m * x3), [1, 80])
check("s=2 periodized heat kernel equals Gaussian-scaled theta",
      P_v2, theta_original(x3, t_from_v) / (2 * mp.sqrt(mp.pi * v2)),
      mp.mpf('1e-50'))

# e^{-v L_1} theta: Fourier series versus completed-square partial theta.
x4 = mp.mpf('0.13')
t4 = mp.mpf('0.8')
v4 = mp.mpf('0.21')
semigroup_fourier = t4**mp.mpf('-0.5') * mp.nsum(
    lambda m: mp.e**(-2 * mp.pi * v4 * abs(m))
    * mp.e**(-mp.pi * m * m / t4) * mp.e**(2j * mp.pi * m * x4),
    [-60, 60]
)
semigroup_partial = t4**mp.mpf('-0.5') * (
    1 + mp.e**(mp.pi * v4 * v4 * t4) * mp.nsum(
        lambda m: mp.e**(-mp.pi * (m + v4 * t4)**2 / t4)
        * (mp.e**(2j * mp.pi * m * x4) + mp.e**(-2j * mp.pi * m * x4)),
        [1, mp.inf]
    )
)
check("e^{-v L_1} theta Fourier = shifted partial theta",
      semigroup_fourier, semigroup_partial, mp.mpf('1e-45'))


# ---------------------------------------------------------------------------
# 5. Green kernel, polylogarithms, fractional Poisson-kernel action
# ---------------------------------------------------------------------------
print("== 5. Fractional Green kernels and polylogarithms ==")

xg = mp.mpf('0.23')
G1_polylog = 2 / (2 * mp.pi) * mp.re(mp.polylog(1, mp.e**(2j * mp.pi * xg)))
G1_log = -1 / mp.pi * mp.log(2 * mp.sin(mp.pi * xg))
check("G_1(x) = -(1/pi) log(2 sin pi x)", G1_polylog, G1_log, mp.mpf('1e-50'))

G2_polylog = 2 / (2 * mp.pi)**2 * mp.re(mp.polylog(2, mp.e**(2j * mp.pi * xg)))
G2_bernoulli = mp.mpf('0.5') * (xg**2 - xg + mp.mpf(1) / 6)
check("G_2(x) = B_2(x)/2", G2_polylog, G2_bernoulli, mp.mpf('1e-50'))

sG = mp.mpf('1.5')
G_series = 2 / (2 * mp.pi)**sG * mp.nsum(
    lambda m: mp.cos(2 * mp.pi * m * xg) / m**sG, [1, mp.inf]
)
G_poly = 2 / (2 * mp.pi)**sG * mp.re(mp.polylog(sG, mp.e**(2j * mp.pi * xg)))
check("G_{3/2} polylog series", G_series, G_poly, mp.mpf('1e-45'))

r = mp.mpf('0.3')
sP = mp.mpf('0.7')
LP_direct = 2 * (2 * mp.pi)**sP * mp.nsum(lambda m: m**sP * r**m, [1, mp.inf])
LP_poly = 2 * (2 * mp.pi)**sP * mp.polylog(-sP, r)
check("L_s P_r(0) = 2(2pi)^s Li_{-s}(r)", LP_direct, LP_poly, mp.mpf('1e-45'))

LP1_direct = 4 * mp.pi * mp.nsum(lambda m: m * r**m, [1, mp.inf])
LP1_rational = 4 * mp.pi * r / (1 - r)**2
check("s=1 Poisson-kernel action rational", LP1_direct, LP1_rational,
      mp.mpf('1e-45'))

inv_direct = 2 * (2 * mp.pi)**(-sP) * mp.nsum(
    lambda m: r**m * mp.cos(2 * mp.pi * m * a) / m**sP, [1, mp.inf]
)
inv_poly = 2 * (2 * mp.pi)**(-sP) * mp.re(
    mp.polylog(sP, r * mp.e**(2j * mp.pi * a))
)
check("L_s^{-1}(P_r-1) polylog formula", inv_direct, inv_poly, mp.mpf('1e-45'))


# ---------------------------------------------------------------------------
# 6. Fractional Laplacian of log theta and fractional Lambert series
# ---------------------------------------------------------------------------
print("== 6. Fractional Laplacian of log theta and Lambert series ==")

xL = mp.mpf('0.23')
tL = mp.mpf('0.7')
Q = mp.e**(-mp.pi / tL)

Theta_series = mp.nsum(lambda m: Q**(m * m) * mp.e**(2j * mp.pi * m * xL),
                       [-50, 50])
Theta_product = mp.nprod(
    lambda n: (1 - Q**(2 * n)) * (1 + Q**(2 * n - 1) * mp.e**(2j * mp.pi * xL))
    * (1 + Q**(2 * n - 1) * mp.e**(-2j * mp.pi * xL)),
    [1, mp.inf]
)
check("Jacobi triple product for Theta", Theta_series, Theta_product,
      mp.mpf('1e-50'))

logTheta_fourier = mp.log(mp.qp(Q * Q, Q * Q)) + 2 * mp.nsum(
    lambda k: (-1)**(k - 1) * Q**k / (k * (1 - Q**(2 * k))) * mp.cos(2 * mp.pi * k * xL),
    [1, mp.inf]
)
check("log Theta Fourier-Lambert expansion", mp.log(mp.re(Theta_series)),
      logTheta_fourier, mp.mpf('1e-45'))

Xi2_series = 2 * (2 * mp.pi)**2 * mp.nsum(
    lambda k: (-1)**(k - 1) * k * Q**k / (1 - Q**(2 * k)) * mp.cos(2 * mp.pi * k * xL),
    [1, mp.inf]
)
Xi2_derivative = -mp.diff(
    lambda xx: mp.log(mp.re(mp.nsum(
        lambda m: Q**(m * m) * mp.e**(2j * mp.pi * m * xx), [-40, 40]))),
    xL, 2
)
check("L_2 log theta = -d_x^2 log theta", Xi2_series, Xi2_derivative,
      mp.mpf('1e-35'))

Xi1_zero = 2 * (2 * mp.pi)**1 * mp.nsum(
    lambda k: (-1)**(k - 1) * Q**k / (1 - Q**(2 * k)), [1, mp.inf]
)
Xi1_odd = 4 * mp.pi * mp.nsum(
    lambda j: Q**(2 * j + 1) / (1 + Q**(2 * j + 1)), [0, mp.inf]
)
check("Xi_1(0,t) simplifies to odd-index Lambert sum", Xi1_zero, Xi1_odd,
      mp.mpf('1e-45'))

# Exact coefficient identity for the fractional Lambert series.
sL = mp.mpf('0.8')
Ncoef = 12
series_coeffs = [mp.mpf(0)] * (Ncoef + 1)
for k in range(1, Ncoef + 1):
    base = (-1)**(k - 1) * k**(sL - 1)
    j = 0
    while k * (2 * j + 1) <= Ncoef:
        series_coeffs[k * (2 * j + 1)] += base
        j += 1


def divisor_coeff(n):
    total = mp.mpf(0)
    for k in range(1, n + 1):
        if n % k == 0 and (n // k) % 2 == 1:
            total += (-1)**(k - 1) * k**(sL - 1)
    return total


ok = all(abs(series_coeffs[n] - divisor_coeff(n)) < mp.mpf('1e-50')
         for n in range(1, Ncoef + 1))
check_true("divisor-sum coefficients of fractional Lambert series", ok)


# ---------------------------------------------------------------------------
# 7. Mellin-Barnes asymptotics and rational twists
# ---------------------------------------------------------------------------
print("== 7. Mellin asymptotics, twisted expansions, Gaussian lemma ==")


def F_s(u, s, N=300):
    return 2 * mp.nsum(lambda m: m**s * mp.e**(-mp.pi * m * m * u), [1, N])


def asym_F(s, u, K=5):
    lead = mp.gamma((s + 1) / 2) * mp.pi**(-(s + 1) / 2) * u**(-(s + 1) / 2)
    corr = 2 * sum(
        (-1)**k * mp.pi**k / mp.factorial(k) * mp.zeta(-s - 2 * k) * u**k
        for k in range(K + 1)
    )
    return lead + corr


u_as = mp.mpf('0.01')
for sv in ['0.5', '1', '1.5', '2']:
    s = mp.mpf(sv)
    val = F_s(u_as, s, 300)
    approx = asym_F(s, u_as, 5)
    tol = mp.mpf('1e-10') if sv != '2' else mp.mpf('1e-40')
    check(f"F_s(u) Mellin asymptotics, s={sv}", val, approx, tol)


# General rational twist C_{r/N}(w) in terms of Hurwitz zeta.
Nrat, rrat = 3, 1
wrat = mp.mpf('2.5')
a_rat = mp.mpf(rrat) / Nrat
C_direct = mp.nsum(lambda m: mp.cos(2 * mp.pi * m * a_rat) / m**wrat,
                   [1, mp.inf])
S_plus = mp.mpf(Nrat)**(-wrat) * sum(
    mp.e**(2j * mp.pi * rrat * j / Nrat) * mp.zeta(wrat, mp.mpf(j) / Nrat)
    for j in range(1, Nrat + 1)
)
S_minus = mp.mpf(Nrat)**(-wrat) * sum(
    mp.e**(-2j * mp.pi * rrat * j / Nrat) * mp.zeta(wrat, mp.mpf(j) / Nrat)
    for j in range(1, Nrat + 1)
)
check("rational cosine Dirichlet series via Hurwitz zeta",
      C_direct, (S_plus + S_minus) / 2, mp.mpf('1e-45'))

def F_half_twist(u, s, N=350):
    return 2 * mp.nsum(
        lambda m: (-1)**m * m**s * mp.e**(-mp.pi * m * m * u), [1, N]
    )


def C_half(w):
    return (2**(1 - w) - 1) * mp.zeta(w)


def asym_half(s, u, K=8):
    return 2 * sum(
        (-1)**k * mp.pi**k / mp.factorial(k) * C_half(-s - 2 * k) * u**k
        for k in range(K + 1)
    )


for sv in ['0.5', '1', '1.5']:
    s = mp.mpf(sv)
    val = F_half_twist(u_as, s, 350)
    approx = asym_half(s, u_as, 8)
    check(f"twisted rational expansion at x=1/2, s={sv}", val, approx,
          mp.mpf('1e-9'))
check("twisted x=1/2 s=2 is exponentially small",
      abs(F_half_twist(u_as, mp.mpf('2'), 100)), 0, mp.mpf('1e-20'))

# Gaussian fractional-Laplacian formula.
for sv in ['0.5', '1', '1.5', '2']:
    s = mp.mpf(sv)
    tg = mp.mpf('0.8')
    val_int = 1 / (2 * mp.pi) * mp.quad(
        lambda xi: abs(xi)**s * tg**mp.mpf('-0.5')
        * mp.e**(-xi**2 / (4 * mp.pi * tg)),
        [-mp.inf, mp.inf]
    )
    closed = 2**s * mp.pi**((s - 1) / 2) * mp.gamma((s + 1) / 2) * tg**(s / 2)
    check(f"fractional Laplacian of Gaussian at 0, s={sv}", val_int, closed,
          mp.mpf('1e-40'))

# Leading coefficient of L_s theta at t -> infinity equals Gaussian value.
slead = mp.mpf('1.3')
lead_theta = (2 * mp.pi)**slead * mp.pi**(-(slead + 1) / 2) * mp.gamma((slead + 1) / 2)
gauss_coeff = 2**slead * mp.pi**((slead - 1) / 2) * mp.gamma((slead + 1) / 2)
check("large-t leading coefficient equals Gaussian fractional value",
      lead_theta, gauss_coeff)


# ---------------------------------------------------------------------------
# 8. Holomorphic fractional theta and cusp behaviour
# ---------------------------------------------------------------------------
print("== 8. Holomorphic fractional theta and cusp behaviour ==")


def F_hol(u, s, N=200):
    return 2 * mp.nsum(lambda m: m**s * mp.e**(-mp.pi * m * m * u), [1, N])


sH = mp.mpf('0.7')
u_large = mp.mpf('5')
val_large = F_hol(u_large, sH, 40)
lead_exp = 2 * mp.e**(-mp.pi * u_large)
check("large-u leading exponential of fractional theta", val_large, lead_exp,
      mp.mpf('1e-25'))

A_s = mp.pi**(-(sH + 1) / 2) * mp.gamma((sH + 1) / 2)
check_true("A_s is nonzero", abs(A_s) > mp.mpf('1e-3'))

qval = mp.mpf('0.2')
u_q = -mp.log(qval) / mp.pi
series_q = 2 * mp.nsum(lambda m: m**sH * qval**(m * m), [1, mp.inf])
check("holomorphic q-series at q=0.2 equals F_s(iu)",
      series_q, F_hol(u_q, sH, 80), mp.mpf('1e-45'))

uD = mp.mpf('0.5')
theta_mod = lambda u: 1 + 2 * mp.nsum(lambda m: mp.e**(-mp.pi * u * m * m),
                                      [1, mp.inf])
F2_direct = 2 * mp.nsum(lambda m: m**2 * mp.e**(-mp.pi * uD * m * m),
                        [1, mp.inf])
F2_deriv = -1 / mp.pi * mp.diff(theta_mod, uD)
check("F_2 equals derivative of theta", F2_direct, F2_deriv, mp.mpf('1e-40'))

print()
print(f"Total checks passed: {PASS_COUNT}")
print("ALL CHECKS PASSED")
