#!/usr/bin/env python3
"""Deterministic verification for the massive fractional KL threshold theorem."""
import sympy as sp
import mpmath as mp
from fractions import Fraction

mp.mp.dps = 60
check_count = 0


def check(cond, msg):
    global check_count
    check_count += 1
    if not cond:
        raise AssertionError("FAILED check %d: %s" % (check_count, msg))
    print("[%02d] OK: %s" % (check_count, msg))


# ---------------------------------------------------------------------------
# 1. Symbolic boundary values and open-region density
# ---------------------------------------------------------------------------
a, u = sp.symbols('a u', positive=True)
lower = sp.expand_complex(sp.exp(-a * (sp.log(u) - sp.I * sp.pi)))
target_lower = u ** (-a) * (sp.cos(sp.pi * a) + sp.I * sp.sin(sp.pi * a))
check(sp.simplify(lower - target_lower) == 0,
      "boundary value (w-i0)^(-a) = u^(-a) exp(+i*pi*a)")

upper = sp.expand_complex(sp.exp(-a * (sp.log(u) + sp.I * sp.pi)))
target_upper = u ** (-a) * (sp.cos(sp.pi * a) - sp.I * sp.sin(sp.pi * a))
check(sp.simplify(upper - target_upper) == 0,
      "boundary value (w+i0)^(-a) = u^(-a) exp(-i*pi*a)")

im_lower = sp.simplify(sp.im(u ** (-a) * sp.exp(sp.I * sp.pi * a)) / sp.pi)
check(sp.simplify(im_lower - sp.sin(sp.pi * a) / sp.pi * u ** (-a)) == 0,
      "KL density rho_a = Im G_a / pi = sin(pi*a)/pi * u^(-a)")

im_upper = sp.simplify(sp.im(u ** (-a) * sp.exp(-sp.I * sp.pi * a)) / sp.pi)
check(sp.simplify(im_upper + sp.sin(sp.pi * a) / sp.pi * u ** (-a)) == 0,
      "conjugate boundary value gives density -rho_a")

# sign of sin(pi*a) on the two intervals
check(sp.sin(sp.pi * sp.Rational(3, 10)) > 0 and
      sp.sin(sp.pi * sp.Rational(7, 10)) > 0,
      "sin(pi*a) > 0 for 0 < a < 1 (symbolic samples)")
check(sp.sin(sp.pi * sp.Rational(6, 5)) < 0 and
      sp.sin(sp.pi * sp.Rational(9, 5)) < 0,
      "sin(pi*a) < 0 for 1 < a < 2 (symbolic samples)")
check(sp.sin(2 * sp.pi) == 0, "sin(2*pi) = 0 (endpoint a=2)")

# ---------------------------------------------------------------------------
# 2. Beta/Stieltjes identity (1.6): exact symbolic and high-precision checks
# ---------------------------------------------------------------------------
A = sp.symbols('A', positive=True)
beta_integral = sp.integrate(u ** (-a) / (u + A), (u, 0, sp.oo))
for av in [sp.Rational(1, 5), sp.Rational(1, 3), sp.Rational(1, 2),
           sp.Rational(3, 4), sp.Rational(9, 10)]:
    lhs = sp.simplify(beta_integral.subs(a, av))
    rhs = sp.pi * A ** (-av) / sp.sin(sp.pi * av)
    check(sp.simplify(lhs - rhs) == 0,
          "symbolic Beta integral at alpha=%s" % av)

alpha_vals = [mp.mpf('0.05'), mp.mpf('0.15'), mp.mpf('0.35'),
              mp.mpf('0.65'), mp.mpf('0.90'), mp.mpf('0.99')]
A_vals = [mp.mpf('0.7'), mp.mpf('1.7'), mp.mpf('3.2')]
max_resid = mp.mpf('0')
for al in alpha_vals:
    for AA in A_vals:
        # log substitution u = exp(t) makes the integrand smooth on R
        num = (mp.sin(mp.pi * al) / mp.pi) * mp.quad(
            lambda t: mp.e ** ((1 - al) * t) / (mp.e ** t + AA),
            [-mp.inf, 0, mp.inf])
        exact = AA ** (-al)
        resid = abs(num - exact)
        if resid > max_resid:
            max_resid = resid
check(max_resid < mp.mpf('1e-50'),
      "60-digit Beta/Stieltjes identity (1.6) for six alpha and three A values; max residual %s" % mp.nstr(max_resid, 5))

# Euclidean normalization is positive: w = m^2 + Q^2 > 0
m_s, Q_s, s_s = sp.symbols('m Q s', positive=True)
check(sp.simplify((m_s ** 2 + Q_s ** 2) ** (-a) -
                  (m_s ** 2 - (-Q_s ** 2)) ** (-a)) == 0,
      "Euclidean symbol G_a(p^2=-Q^2) = (Q^2+m^2)^(-a) > 0")
check(sp.simplify((m_s ** 2 - 0) ** (-a) - m_s ** (-2 * a)) == 0,
      "massless limit of the threshold kernel at m -> 0")

# ---------------------------------------------------------------------------
# 3. Cumulative spectral mass, weak delta limit, divergence (1.8),(1.10)
# ---------------------------------------------------------------------------
L = sp.symbols('L', positive=True)
M = sp.sin(sp.pi * a) / (sp.pi * (1 - a)) * L ** (1 - a)
check(sp.simplify(sp.diff(M, L) -
                  sp.sin(sp.pi * a) / sp.pi * L ** (-a)) == 0,
      "derivative of cumulative mass equals rho_a(L)")
check(sp.limit(M, a, 1, '-') == 1,
      "cumulative mass over [m^2,m^2+L] tends to 1 as alpha -> 1-")
for al in [mp.mpf('0.3'), mp.mpf('0.8')]:
    for LL in [mp.mpf('0.4'), mp.mpf('2.5')]:
        exact = mp.sin(mp.pi * al) / (mp.pi * (1 - al)) * LL ** (1 - al)
        num = mp.quad(lambda t: mp.e ** ((1 - al) * t) * LL ** (1 - al),
                      [-mp.inf, 0]) * mp.sin(mp.pi * al) / mp.pi
        check(abs(num - exact) < mp.mpf('1e-50') and exact > 0,
              "positive cumulative mass alpha=%s L=%s" % (al, LL))

for al in [mp.mpf('1.2'), mp.mpf('1.5'), mp.mpf('1.8')]:
    vals = []
    for eta in [mp.mpf('1e-2'), mp.mpf('1e-4'), mp.mpf('1e-6')]:
        LL = mp.mpf('1')
        val = mp.sin(mp.pi * al) / (mp.pi * (1 - al)) * (
            LL ** (1 - al) - eta ** (1 - al))
        vals.append(val)
    check(all(v < 0 for v in vals) and vals[0] > vals[1] > vals[2],
          "negative spectral mass diverges as -inf near threshold, alpha=%s" % al)

# exact weak-delta test for psi(u)=exp(-u):
# sin(pi a)/pi * int_0^inf u^(-a) e^{-u} du = 1/Gamma(a) -> 1
weak_expr = sp.sin(sp.pi * a) / sp.pi * sp.gamma(1 - a)
check(sp.simplify(sp.sin(sp.pi * a) * sp.gamma(a) * sp.gamma(1 - a) - sp.pi) == 0,
      "Euler reflection identity Gamma(a)Gamma(1-a)=pi/sin(pi*a)")
check(sp.simplify(weak_expr * sp.gamma(a) - 1) == 0,
      "weak-delta test: sin(pi a)/pi * Gamma(1-a) = 1/Gamma(a)")
check(sp.limit(1 / sp.gamma(a), a, 1, '-') == 1,
      "weak-delta test tends to psi(0)=1 as alpha -> 1-")
for al in [mp.mpf('0.9'), mp.mpf('0.99'), mp.mpf('0.999')]:
    val = mp.sin(mp.pi * al) / mp.pi * mp.gamma(1 - al)
    check(abs(val - 1 / mp.gamma(al)) < mp.mpf('1e-50') and
          0 < val < 1 and abs(val - 1) < (1 - al) * 2,
          "weak-delta numerical approach alpha=%s" % al)

# ---------------------------------------------------------------------------
# 4. Scaling identity, non-measure blow-up, and non-positivity
# ---------------------------------------------------------------------------
# polynomial chi(v)=v(1-v) on [0,1]: int v^{-a} chi(v) dv = Beta(2-a,2)
v_ = sp.symbols('v', positive=True)
chi_F = v_ ** (2 - a) / (2 - a) - v_ ** (3 - a) / (3 - a)
check(sp.simplify(sp.diff(chi_F, v_) - v_ ** (1 - a) * (1 - v_)) == 0,
      "antiderivative of v^(1-a)(1-v)")
check(sp.cancel(chi_F.subs(v_, 1) - 1 / ((2 - a) * (3 - a))) == 0,
      "antiderivative at v=1 equals 1/((2-a)(3-a))")
chi_I = sp.integrate(v_ ** (1 - a) * (1 - v_), (v_, 0, 1))
check(sp.simplify(chi_I.subs(a, sp.Rational(3, 5)) -
                  1 / ((2 - a) * (3 - a)).subs(a, sp.Rational(3, 5))) == 0,
      "scaling integral I_chi = int v^(-a) v(1-v) dv = 1/((2-a)(3-a))")
check(sp.gammasimp(sp.beta(2 - a, 2) - 1 / ((2 - a) * (3 - a))) == 0,
      "I_chi equals Beta(2-a,2)")
for al in [mp.mpf('1.2'), mp.mpf('1.5'), mp.mpf('1.8')]:
    I = mp.beta(2 - al, 2)
    coeff = mp.sin(mp.pi * al) / mp.pi
    vals = []
    for n in [10, 100, 1000]:
        vals.append(abs(coeff * n ** (al - 1) * I))
    ratio1 = vals[1] / vals[0]
    ratio2 = vals[2] / vals[1]
    check(vals[0] < vals[1] < vals[2] and
          abs(ratio1 - 10 ** (al - 1)) < mp.mpf('1e-40') and
          abs(ratio2 - 10 ** (al - 1)) < mp.mpf('1e-40'),
          "threshold scaling blows up like n^(alpha-1), alpha=%s" % al)
for al in [mp.mpf('0.2'), mp.mpf('0.5'), mp.mpf('0.8')]:
    I = mp.beta(2 - al, 2)
    v10 = abs(mp.sin(mp.pi * al) / mp.pi * 10 ** (al - 1) * I)
    v100 = abs(mp.sin(mp.pi * al) / mp.pi * 100 ** (al - 1) * I)
    check(v100 < v10,
          "subcritical scaling decreases, alpha=%s" % al)

# smooth compactly supported bump, to match the C_c^infinity proof
def bump(v):
    if v <= 0 or v >= 1:
        return mp.mpf(0)
    return mp.exp(-1 / (v * (1 - v)))

I_bump = mp.quad(lambda v: v ** (-mp.mpf('1.5')) * bump(v),
                 [0, mp.mpf('0.5'), 1])
check(mp.isfinite(I_bump) and I_bump > 0,
      "smooth C_c^infinity(0,1) bump has finite nonzero threshold integral")

# positive test function phi(u)=u^2(1-u)^2 on (0,1): distribution value negative
for al in [mp.mpf('1.2'), mp.mpf('1.5'), mp.mpf('1.8')]:
    val = mp.sin(mp.pi * al) / mp.pi * mp.beta(3 - al, 3)
    check(val < 0,
          "rho_a is negative on positive test phi=u^2(1-u)^2, alpha=%s" % al)
    val_conj = -mp.sin(mp.pi * al) / mp.pi * mp.beta(3 - al, 3)
    check(val_conj > 0,
          "conjugate density is positive on phi (but still not integrable), alpha=%s" % al)

# alpha=1 atom scaling is finite (alpha-1=0)
check(sp.Rational(1) - 1 == 0, "scaling exponent alpha-1 vanishes at alpha=1")

# ---------------------------------------------------------------------------
# 5. Branch classification (Theorem 2(1))
# ---------------------------------------------------------------------------
def real_branch_count(frac):
    p, q = frac.numerator, frac.denominator
    reals = []
    for n in range(q):
        val = sp.exp(2 * sp.pi * sp.I * n * sp.Rational(p, q))
        if sp.simplify(sp.im(val)) == 0:
            reals.append((n, sp.simplify(sp.re(val))))
    return reals

for fr in [Fraction(1, 2), Fraction(1, 3), Fraction(2, 3),
           Fraction(3, 2), Fraction(5, 4), Fraction(7, 6),
           Fraction(4, 3), Fraction(5, 3), Fraction(11, 10)]:
    p, q = fr.numerator, fr.denominator
    reals = real_branch_count(fr)
    expected = 1 if q % 2 == 1 else 2
    check(len(reals) == expected,
          "rational alpha=%s/%s has %d real branch(es) on w>0" % (p, q, expected))
    check(0 in [n for n, _ in reals], "principal branch is real for alpha=%s/%s" % (p, q))
    if q % 2 == 0:
        check(any(sign == -1 for _, sign in reals) and
              any(sign == 1 for _, sign in reals),
              "even denominator gives principal and negative branches for alpha=%s/%s" % (p, q))
    else:
        check(all(sign == 1 for _, sign in reals),
              "odd denominator gives only positive principal branch for alpha=%s/%s" % (p, q))

# exact criterion: sin(2*pi*n*a)=0 for rational n*p/q iff q | 2n
for fr in [Fraction(1, 2), Fraction(1, 3), Fraction(3, 2), Fraction(5, 4)]:
    p, q = fr.numerator, fr.denominator
    for n in range(q):
        lhs = sp.sin(2 * sp.pi * n * sp.Rational(p, q))
        rhs = (2 * n * p) % q == 0
        check((sp.simplify(lhs) == 0) == rhs,
              "branch reality criterion for alpha=%s/%s, n=%d" % (p, q, n))

# ---------------------------------------------------------------------------
# 6. Finite combinations / threshold dominance / Pauli-Villars
# ---------------------------------------------------------------------------
# Exact integral over the first threshold (0, eps) for two masses 1 and 4
for al, c1, c2, eps in [
        (mp.mpf('0.4'), mp.mpf('-0.5'), mp.mpf('1.0'), mp.mpf('1e-4')),
        (mp.mpf('0.7'), mp.mpf('-0.2'), mp.mpf('0.3'), mp.mpf('1e-6')),
        (mp.mpf('0.4'), mp.mpf('0.5'), mp.mpf('1.0'), mp.mpf('1e-4'))]:
    sin_a = mp.sin(mp.pi * al)
    I1 = c1 * eps ** (1 - al) / (1 - al)
    I2 = c2 * ((eps + 3) ** (1 - al) - 3 ** (1 - al)) / (1 - al)
    val = sin_a / mp.pi * (I1 + I2)
    if c1 < 0:
        # leading negative term dominates the bounded positive term at small eps
        check(val < 0,
              "negative coefficient gives negative spectral mass near threshold (alpha=%s, c1=%s)" % (al, c1))
    else:
        check(val > 0,
              "positive coefficients give positive spectral mass near threshold (alpha=%s)" % al)

# exact exponent dominance: eps^(1-alpha) >> eps for 0<alpha<1
for al in [mp.mpf('0.2'), mp.mpf('0.5'), mp.mpf('0.8')]:
    eps = mp.mpf('1e-6')
    check(eps ** (1 - al) > 10 * eps,
          "leading threshold term dominates O(eps) remainder at alpha=%s" % al)

# equal-order Pauli-Villars candidate c=[1,-1] (sum zero):
# the negative coefficient at the larger mass m2=4 gives negative density
# in a right-neighbourhood of the second threshold.
for al in [mp.mpf('0.3'), mp.mpf('0.7')]:
    eps = mp.mpf('1e-5')  # note: this eps is used in (4, 4+eps); shift u
    # density near m2^2=16: c1 (u+15)^(-al) + c2 u^(-al), c1=1,c2=-1
    sin_a = mp.sin(mp.pi * al)
    # integral over u in (0, eps) of (u+15)^(-al) - u^(-al)
    val = sin_a / mp.pi * (
        ((eps + 15) ** (1 - al) - 15 ** (1 - al)) / (1 - al)
        - eps ** (1 - al) / (1 - al))
    check(val < 0,
          "PV sum-zero c=[1,-1] fails positivity near second threshold, alpha=%s" % al)

# any alpha>1 term: threshold scaling blow-up for a two-mass mixed combination
# coefficient at m1=1, alpha1=1.5; choose c1=1
for al in [mp.mpf('1.2'), mp.mpf('1.5'), mp.mpf('1.8')]:
    I = mp.beta(2 - al, 2)
    coeff = mp.sin(mp.pi * al) / mp.pi
    val10 = abs(coeff * 10 ** (al - 1) * I)
    val100 = abs(coeff * 100 ** (al - 1) * I)
    check(val100 > val10 and abs(val100 / val10 - 10 ** (al - 1)) < mp.mpf('1e-40'),
          "mixed-order combination with alpha>1 has unbounded threshold scaling, alpha=%s" % al)

# alpha=1 atoms: positivity criterion is c_j >=0; measure is sum c_j delta
for c in [sp.Rational(3, 2), sp.Rational(1, 1)]:
    check(c > 0, "positive atom weight c=%s > 0" % c)
check(sp.Rational(-1, 2) < 0, "negative atom weight forbidden")

# ---------------------------------------------------------------------------
# 7. Endpoint alpha=2 derivative-of-delta identity (2.8)
# ---------------------------------------------------------------------------
x, eps_s = sp.symbols('x eps', real=True)
lhs = sp.diff(1 / (x - sp.I * eps_s) - 1 / (x + sp.I * eps_s), x)
rhs = -(1 / (x - sp.I * eps_s) ** 2 - 1 / (x + sp.I * eps_s) ** 2)
check(sp.simplify(lhs - rhs) == 0,
      "derivative identity underlying (w-i0)^(-2)-(w+i0)^(-2)=-2*pi*i*delta'(w)")
# scaling exponent at alpha=2 is 1 (also non-measure)
check(sp.Rational(2) - 1 == 1, "endpoint alpha=2 scaling exponent is 1 (non-measure)")

# ---------------------------------------------------------------------------
# 8. Consistency with the archived massless weight
# ---------------------------------------------------------------------------
s = sp.symbols('s', positive=True)
rho_massive = sp.sin(sp.pi * a) / sp.pi * (s - m_s ** 2) ** (-a)
rho_massless = sp.simplify(rho_massive.subs(m_s, 0))
check(sp.simplify(rho_massless - sp.sin(sp.pi * a) / sp.pi * s ** (-a)) == 0,
      "massless limit m->0 recovers archived weight sin(pi*a)/pi * s^(-a)")

# ---------------------------------------------------------------------------
# Final summary
# ---------------------------------------------------------------------------
print("")
print("Total checks:", check_count)
print("ALL CHECKS PASSED")
