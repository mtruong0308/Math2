#!/usr/bin/env python3
"""Deterministic verification for the S^2 fractional-resistance metricity theorem.

Uses only Python 3 + mpmath + sympy (no SciPy).
The final line of output is: ALL CHECKS PASSED
"""
import sys
import mpmath as mp
import sympy as sp

mp.mp.dps = 32

print("=" * 72)
print("Verification of global metricity of R_s on S^2 for 1 < s <= 3/2")
print("=" * 72)

# ----------------------------------------------------------------------
# 1. Symbolic identities used in the proof
# ----------------------------------------------------------------------
print("\n[1] Symbolic identities")

x, t, gam = sp.symbols('x t gam', real=True)
d, r = sp.symbols('d r', positive=True)
z = sp.cosh(t) - x

# H identity: x^2 - 3 + 2x cosh(t) = 2x(cosh(t)-x) - 3(1-x^2)
H1 = x**2 - 3 + 2*x*sp.cosh(t)
H2 = 2*x*(sp.cosh(t) - x) - 3*(1 - x**2)
assert sp.simplify(H1 - H2) == 0
print("  H identity ........................ OK")

# Derivative of sin(gamma) * (cosh t - cos gamma)^(-3/2)
z_gam = sp.cosh(t) - sp.cos(gam)
expr = sp.sin(gam) * z_gam**(-sp.Rational(3, 2))
dexpr = sp.diff(expr, gam)
rhs = sp.cos(gam)*z_gam**(-sp.Rational(3, 2)) \
      - sp.Rational(3, 2)*sp.sin(gam)**2*z_gam**(-sp.Rational(5, 2))
assert sp.simplify(dexpr - rhs) == 0
print("  second derivative kernel identity . OK")

# Riesz ratio algebra: A_{5/2}(r,d)/A_{3/2}(r,d) = (1/(3d))(1+y+y^2)
A5 = sp.Rational(2, 3) * (d**(-sp.Rational(3, 2)) - (r+d)**(-sp.Rational(3, 2)))
A3 = 2 * (d**(-sp.Rational(1, 2)) - (r+d)**(-sp.Rational(1, 2)))
y = (1 + r/d)**(-sp.Rational(1, 2))
ratio_expr = A5 / A3
target = (1/(3*d)) * (1 + y + y**2)
assert sp.simplify(ratio_expr - target) == 0
assert sp.simplify((1 + y + y**2) - 1) == sp.simplify(y + y**2)
print("  Riesz ratio algebra ............... OK")

# The expression (1 + y + y^2) is >= 1 for 0 < y < 1 (numerically/symbolically trivial)
print("  ratio >= 1/(3d) follows from y+y^2 > 0")

# ----------------------------------------------------------------------
# 2. Bessel coefficient identity (2.4) <-> (2.9)
# ----------------------------------------------------------------------
print("\n[2] Bessel coefficient identity")

def bessel_series_side(s, tt, K=80):
    """Sum_{k>=0} t^(2s+2k-2)/(16^k k! Gamma(k+s-1/2))."""
    total = mp.mpf('0')
    tpow = tt**(2*s - 2)
    factpow = mp.mpf('1')
    for k in range(K):
        term = tpow / (factpow * mp.gamma(k + s - mp.mpf('0.5')))
        total += term
        # next term: t^2 / (16*(k+1))
        tpow *= tt*tt
        factpow *= 16 * (k + 1)
    return total

def bessel_closed_side(s, tt):
    nu = s - mp.mpf('1.5')
    return 4**(s - mp.mpf('1.5')) * tt**(s - mp.mpf('0.5')) * mp.besseli(nu, tt/2)

max_bessel_err = mp.mpf('0')
for ss in [mp.mpf('1.2'), mp.mpf('1.5'), mp.mpf('1.9')]:
    for tt in [mp.mpf('0.2'), mp.mpf('0.7'), mp.mpf('1.5')]:
        lhs = bessel_series_side(ss, tt, K=70)
        rhs = bessel_closed_side(ss, tt)
        err = abs(lhs - rhs) / abs(rhs)
        max_bessel_err = max(max_bessel_err, err)
        assert err < mp.mpf('1e-25'), (ss, tt, err)
print(f"  max relative error = {mp.nstr(max_bessel_err, 5)}  OK")

# ----------------------------------------------------------------------
# 3. Integral representations vs exact s=2 formula
# ----------------------------------------------------------------------
print("\n[3] Integral formulas against the exact s=2 closed form")

def R_integral(s, g):
    """Formula (0.5), with substitution t=u^2 to handle t=0 smoothly."""
    s = mp.mpf(s); g = mp.mpf(g)
    nu = s - mp.mpf('1.5')
    sg2 = mp.sin(g/2)**2
    def integrand_u(u):
        if u == 0:
            return mp.mpf('0')
        tt = u*u
        w = tt**(s - mp.mpf('0.5')) * mp.besseli(nu, tt/2)
        sh2 = mp.sinh(tt/2)**2
        z0 = 2*sh2
        zg = 2*(sh2 + sg2)
        bracket = z0**(-mp.mpf('0.5')) - zg**(-mp.mpf('0.5'))
        return 2*u*w*bracket
    val = mp.quad(integrand_u, [0, 1, mp.inf])
    C = 1/(2**mp.mpf('1.5') * mp.sqrt(mp.pi) * mp.gamma(s))
    return C * val

def Rprime_integral(s, g):
    """Formula (0.4), with substitution t=u^2."""
    s = mp.mpf(s); g = mp.mpf(g)
    nu = s - mp.mpf('1.5')
    def integrand_u(u):
        if u == 0:
            return mp.mpf('0')
        tt = u*u
        w = tt**(s - mp.mpf('0.5')) * mp.besseli(nu, tt/2)
        # stable cosh(t)-cos(g) = 2(sinh^2(t/2)+sin^2(g/2))
        zz = 2*(mp.sinh(tt/2)**2 + mp.sin(g/2)**2)
        return 2*u*w*zz**(-mp.mpf('1.5'))
    val = mp.quad(integrand_u, [0, 1, mp.inf])
    C = 1/(2**mp.mpf('2.5') * mp.sqrt(mp.pi) * mp.gamma(s))
    return C * mp.sin(g) * val

def R2_exact(g):
    return (mp.pi**2/6 - mp.polylog(2, mp.cos(g/2)**2))/(2*mp.pi)

def R2prime_exact(g):
    # derivative of (pi^2/6 - Li2(cos^2(g/2)))/(2pi)
    u = mp.cos(g/2)**2
    # dLi2(u)/dg = log(1-u) * sin(g)/(2u)
    dli = mp.log(1-u) * mp.sin(g)/(2*u)
    return -dli/(2*mp.pi)

max_R2_err = mp.mpf('0')
max_R2p_err = mp.mpf('0')
for gg in [mp.mpf('0.3'), mp.pi/3, mp.pi/2, mp.mpf('2.4')]:
    ri = R_integral(2, gg)
    re = R2_exact(gg)
    err = abs(ri - re) / abs(re)
    max_R2_err = max(max_R2_err, err)
    assert err < mp.mpf('1e-24'), (gg, err)
    rpi = Rprime_integral(2, gg)
    rpe = R2prime_exact(gg)
    errp = abs(rpi - rpe) / abs(rpe)
    max_R2p_err = max(max_R2p_err, errp)
    assert errp < mp.mpf('1e-24'), (gg, errp)
print(f"  R_2 max relative error         = {mp.nstr(max_R2_err, 5)}")
print(f"  R_2' max relative error        = {mp.nstr(max_R2p_err, 5)}  OK")

# ----------------------------------------------------------------------
# 4. Monotonicity of sigma_s: exact log derivative formula (3.4)
# ----------------------------------------------------------------------
print("\n[4] Monotonicity of sigma_s(t) = w_s(t)/sinh(t)")

def sigma_logderiv(s, tt):
    s = mp.mpf(s); tt = mp.mpf(tt)
    nu = s - mp.mpf('1.5')
    a = 2*nu + 1
    ratio = mp.besseli(nu+1, tt/2)/mp.besseli(nu, tt/2)
    return a/tt + mp.mpf('0.5')*ratio - mp.cosh(tt)/mp.sinh(tt)

max_logd = -mp.inf
for ss in [mp.mpf('1.05'), mp.mpf('1.2'), mp.mpf('1.4'), mp.mpf('1.5')]:
    for tt in [mp.mpf('0.01'), mp.mpf('0.1'), mp.mpf('0.5'),
               mp.mpf('1'), mp.mpf('2'), mp.mpf('5'), mp.mpf('10')]:
        val = sigma_logderiv(ss, tt)
        max_logd = max(max_logd, val)
        assert val < 0, (ss, tt, val)
print(f"  maximum log-derivative sampled = {mp.nstr(max_logd, 6)} < 0  OK")

# ----------------------------------------------------------------------
# 5. Strict negativity of R_s'' for 1 < s <= 3/2
# ----------------------------------------------------------------------
print("\n[5] Strict concavity: R_s''(gamma) < 0")

def Rpp_integral(s, g):
    """Formula (0.6) combined as (C_s/2)∫ w H z^(-5/2) dt."""
    s = mp.mpf(s); g = mp.mpf(g)
    nu = s - mp.mpf('1.5')
    xx = mp.cos(g)
    def integrand_u(u):
        if u == 0:
            return mp.mpf('0')
        tt = u*u
        w = tt**(s - mp.mpf('0.5')) * mp.besseli(nu, tt/2)
        zz = 2*(mp.sinh(tt/2)**2 + mp.sin(g/2)**2)
        H = xx*xx - 3 + 2*xx*mp.cosh(tt)
        return 2*u*w*H*zz**(-mp.mpf('2.5'))
    val = mp.quad(integrand_u, [0, 1, mp.inf])
    C = 1/(2**mp.mpf('2.5') * mp.sqrt(mp.pi) * mp.gamma(s))
    return (C/2) * val

max_Rpp = -mp.inf
for ss in [mp.mpf('1.1'), mp.mpf('1.25'), mp.mpf('1.4'), mp.mpf('1.5')]:
    for gg in [mp.mpf('0.05'), mp.mpf('0.3'), mp.mpf('0.8'),
               mp.pi/2, mp.mpf('2.3'), mp.mpf('3.0')]:
        val = Rpp_integral(ss, gg)
        max_Rpp = max(max_Rpp, val)
        assert val < 0, (ss, gg, val)
print(f"  maximum sampled R_s'' = {mp.nstr(max_Rpp, 6)} < 0  OK")

# ----------------------------------------------------------------------
# 6. Triangle inequality on spherical side triples
# ----------------------------------------------------------------------
print("\n[6] Triangle inequality on spherical triples")

# Cache R_s at angles
cache = {}
def R_cached(s, g):
    key = (str(s), mp.nstr(mp.mpf(g), 20))
    if key not in cache:
        cache[key] = R_integral(s, g)
    return cache[key]

# Each tuple is (alpha, beta, gamma): distances from z to x, y and x to y.
# All obey |alpha-beta| <= gamma <= alpha+beta and alpha+beta+gamma <= 2*pi.
triples = [
    (mp.mpf('0.05'), mp.mpf('0.05'), mp.mpf('0.10')),
    (mp.mpf('0.70'), mp.mpf('0.70'), mp.mpf('1.40')),
    (mp.pi/2,        mp.pi/2,         mp.pi),
    (mp.mpf('1.40'), mp.mpf('1.90'),  mp.mpf('2.70')),
    (mp.mpf('0.20'), mp.mpf('2.90'),  mp.mpf('2.95')),
]
min_margin = mp.inf
for ss in [mp.mpf('1.1'), mp.mpf('1.35'), mp.mpf('1.5')]:
    for alpha, beta, gamma in triples:
        Ra = R_cached(ss, alpha)
        Rb = R_cached(ss, beta)
        Rg = R_cached(ss, gamma)
        margin = Ra + Rb - Rg
        min_margin = min(min_margin, margin)
        assert margin > 0, (ss, alpha, beta, gamma, margin)
print(f"  minimum triangle margin sampled = {mp.nstr(min_margin, 6)} > 0  OK")

# Also check strict increase on [0, pi] at a few points for s=3/2
prev = None
for gg in [mp.mpf('0.05'), mp.mpf('0.5'), mp.mpf('1.0'), mp.mpf('1.57'), mp.mpf('2.5'), mp.mpf('3.1')]:
    val = R_cached(mp.mpf('1.5'), gg)
    if prev is not None:
        assert val > prev
    prev = val
print("  strict increase at s=3/2 .......... OK")

# ----------------------------------------------------------------------
# 7. Sharpness checks: s=3/2 holds, s>3/2 fails on collinear triples
# ----------------------------------------------------------------------
print("\n[7] Sharpness checks on collinear triples (eps, eps, 2eps)")

for ss in [mp.mpf('1.5'), mp.mpf('1.6'), mp.mpf('2.0')]:
    eps = mp.mpf('0.05')
    excess = R_cached(ss, 2*eps) - 2*R_cached(ss, eps)
    print(f"  s={mp.nstr(ss,4)}: R(2eps)-2R(eps) = {mp.nstr(excess, 8)}")
    if ss <= mp.mpf('1.5'):
        assert excess < 0, (ss, excess)   # concavity at boundary
    else:
        assert excess > 0, (ss, excess)   # archived failure region

# ----------------------------------------------------------------------
# Final
# ----------------------------------------------------------------------
print("\n" + "=" * 72)
print("ALL CHECKS PASSED")
print("=" * 72)
sys.exit(0)
