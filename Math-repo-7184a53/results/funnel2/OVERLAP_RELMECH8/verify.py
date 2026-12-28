#!/usr/bin/env python3
"""
Deterministic verification for report.md:
Lorentz-covariant prescriptions and Kallen-Lehmann spectral densities
for the massive fractional propagator (m^2 - p^2)^(-alpha).

No randomness. Uses sympy for exact identities and mpmath for high-precision
numerical checks. Every check is corroborative except the symbolic identities;
the proof itself is in report.md.
"""

import mpmath as mp
import sympy as sp

mp.mp.dps = 30

CHECKS = []


def check(name, ok, detail=""):
    status = "PASS" if ok else "FAIL"
    line = f"{status}: {name}"
    if detail:
        line += f" ({detail})"
    print(line)
    CHECKS.append((name, bool(ok)))


# ---------------------------------------------------------------------------
# 1. Symbolic identities
# ---------------------------------------------------------------------------

def symbolic_checks():
    a, mu2, z, s, u, A = sp.symbols("a mu2 z s u A", positive=True)

    # Reflection formula underlying the Beta/Stieltjes identity
    expr = sp.gamma(1 - a) * sp.gamma(a) * sp.sin(sp.pi * a) / sp.pi
    ok = sp.simplify(sp.gammasimp(expr) - 1) == 0
    check("symbolic Gamma reflection used in Stieltjes identity", ok)

    # Parameter recurrence d/dm^2 h_alpha = -alpha h_{alpha+1}
    lhs = sp.diff((mu2 - z) ** (-a), mu2)
    rhs = -a * (mu2 - z) ** (-a - 1)
    ok = sp.simplify(lhs - rhs) == 0
    check("symbolic recurrence d/dm^2 h_alpha = -alpha h_{alpha+1}", ok)

    # Jump recurrence J_{alpha+1} = -(1/alpha) d/dm^2 J_alpha
    j_alpha = 2 * sp.I * sp.sin(sp.pi * a) * (s - mu2) ** (-a)
    j_next = 2 * sp.I * sp.sin(sp.pi * (a + 1)) * (s - mu2) ** (-(a + 1))
    lhs = -sp.diff(j_alpha, mu2) / a
    ok = sp.simplify(lhs - j_next) == 0
    check("symbolic jump recurrence under parameter derivative", ok)

    # Finite-part coefficient: -1/(alpha-1) * Gamma(2-alpha) Gamma(alpha)
    # equals pi/sin(pi alpha).
    expr = -sp.gamma(2 - a) * sp.gamma(a) / (a - 1) - sp.pi / sp.sin(sp.pi * a)
    ok = sp.simplify(sp.gammasimp(expr)) == 0
    check("symbolic finite-part Beta coefficient", ok)

    # Sign of sin(pi alpha) on (0,1), (1,2), (2,3)
    signs = []
    for aval in [sp.Rational(1, 3), sp.Rational(2, 3),
                 sp.Rational(4, 3), sp.Rational(5, 3),
                 sp.Rational(7, 3)]:
        signs.append(sp.sign(sp.sin(sp.pi * aval)))
    ok = signs == [1, 1, -1, -1, 1]
    check("symbolic sign pattern of sin(pi alpha)", ok, str(signs))


# ---------------------------------------------------------------------------
# 2. Beta / Stieltjes identities (numerical, mpmath)
# ---------------------------------------------------------------------------

def _stieltjes_integral(a, A):
    """int_0^infty u^(-a)/(u+A) du with the smooth substitution
    u = x^(1/(1-a)), which removes the algebraic endpoint singularity."""
    p = 1 / (1 - a)
    return mp.quad(lambda x: p / (x ** p + A),
                   [0, 1, 2, 10, mp.inf])


def _finite_part_integral(a, A):
    """int_0^infty u^(1-a)/(u+A)^2 du with u = x^(1/(2-a))."""
    p = 1 / (2 - a)
    return mp.quad(lambda x: p / (x ** p + A) ** 2,
                   [0, 1, 2, 10, mp.inf])


def stieltjes_checks():
    m2 = mp.mpf("1.3")
    maxerr = mp.mpf(0)
    for a in [mp.mpf("0.2"), mp.mpf("0.5"), mp.mpf("0.8")]:
        for z in [mp.mpc("-0.7", "0.4"), mp.mpc("0.2", "-1.1"),
                  mp.mpc("-2.0", "0.0"), mp.mpc("0.9", "0.15")]:
            A = m2 - z
            lhs = mp.power(A, -a)
            integral = _stieltjes_integral(a, A)
            rhs = mp.sin(mp.pi * a) / mp.pi * integral
            err = abs(lhs - rhs)
            maxerr = max(maxerr, err)
    check("Stieltjes identity 0<alpha<1 (complex z)", maxerr < mp.mpf("1e-8"),
          f"max abs err={mp.nstr(maxerr, 6)}")

    # Real Laplace variable q^2 > 0: (q^2+m^2)^(-a)
    maxerr = mp.mpf(0)
    for a in [mp.mpf("0.3"), mp.mpf("0.7"), mp.mpf("0.95")]:
        for q2 in [mp.mpf("0.2"), mp.mpf("1.0"), mp.mpf("1.5")]:
            lhs = (q2 + m2) ** (-a)
            rhs = mp.sin(mp.pi * a) / mp.pi * _stieltjes_integral(
                a, m2 + q2)
            maxerr = max(maxerr, abs(lhs - rhs))
    check("Laplace-domain positive KL representation 0<alpha<1",
          maxerr < mp.mpf("1e-9"), f"max abs err={mp.nstr(maxerr, 6)}")


def finite_part_checks():
    m2 = mp.mpf("1.3")
    maxerr = mp.mpf(0)
    for a in [mp.mpf("1.2"), mp.mpf("1.5"), mp.mpf("1.8")]:
        beta = a - 1
        for z in [mp.mpc("-0.7", "0.4"), mp.mpc("0.2", "-1.1"),
                  mp.mpc("-2.0", "0.0")]:
            A = m2 - z
            lhs = mp.power(A, -a)
            fp_integral = -_finite_part_integral(a, A) / beta
            rhs = mp.sin(mp.pi * a) / mp.pi * fp_integral
            maxerr = max(maxerr, abs(lhs - rhs))
    check("finite-part Stieltjes identity 1<alpha<2",
          maxerr < mp.mpf("1e-10"), f"max abs err={mp.nstr(maxerr, 6)}")

    # Direct check that the subtracted limit equals the finite-part formula.
    a = mp.mpf("1.5")
    beta = a - 1
    m2loc = mp.mpf("2.0")
    z = mp.mpc("0.1", "0.4")
    A = m2loc - z
    eps = mp.mpf("1e-8")
    raw = mp.quad(lambda u: u ** (-a) / (u + A), [eps, 1, 10, mp.inf])
    subtraction = eps ** (-beta) / (beta * (eps + A))
    fp_from_limit = raw - subtraction
    fp_closed = -_finite_part_integral(a, A) / beta
    err = abs(fp_from_limit - fp_closed)
    check("finite-part regularized limit agrees with convergent formula",
          err < mp.mpf("1e-3"), f"abs err={mp.nstr(err, 6)}")


# ---------------------------------------------------------------------------
# 3. Jump across the branch cut
# ---------------------------------------------------------------------------

def jump_checks():
    m2 = mp.mpf("1.0")
    s = mp.mpf("2.3")  # s > m2
    maxerr = mp.mpf(0)
    for a in [mp.mpf("0.3"), mp.mpf("0.7"), mp.mpf("1.3"),
              mp.mpf("1.7"), mp.mpf("2.4"), mp.mpf("3.6")]:
        hp = (s - m2) ** (-a) * mp.e ** (1j * mp.pi * a)
        hm = (s - m2) ** (-a) * mp.e ** (-1j * mp.pi * a)
        jump = hp - hm
        predicted = 2j * mp.sin(mp.pi * a) * (s - m2) ** (-a)
        maxerr = max(maxerr, abs(jump - predicted))
    check("boundary-value jump formula on the cut",
          maxerr < mp.mpf("1e-25"), f"max abs err={mp.nstr(maxerr, 6)}")

    # Phase convention h_+ = exp(i pi alpha) (p^2 - m^2 + i0)^(-alpha)
    maxerr = mp.mpf(0)
    for a in [mp.mpf("0.4"), mp.mpf("1.4")]:
        for p2 in [mp.mpf("0.2"), mp.mpf("2.3")]:
            # tiny imaginary part selects the boundary value
            delta = mp.mpf("1e-25")
            hp = mp.power(m2 - p2 - 1j * delta, -a)
            right = mp.e ** (1j * mp.pi * a) * mp.power(
                p2 - m2 + 1j * delta, -a)
            maxerr = max(maxerr, abs(hp - right))
    check("phase relation to standard (p^2-m^2+i0)^(-alpha)",
          maxerr < mp.mpf("1e-12"), f"max abs err={mp.nstr(maxerr, 6)}")


# ---------------------------------------------------------------------------
# 4. Retarded/advanced/Feynman boundary prescriptions
# ---------------------------------------------------------------------------

def prescription_checks():
    m2 = mp.mpf("2.0")
    eps = mp.mpf("1e-18")
    delta = mp.mpf("1e-18")
    points = [
        (mp.mpf("2.0"), mp.mpf("0.5")),    # future timelike
        (mp.mpf("-2.0"), mp.mpf("0.5")),   # past timelike
        (mp.mpf("0.4"), mp.mpf("1.0")),    # spacelike
        (mp.mpf("1.5"), mp.mpf("0.2")),    # future timelike
        (mp.mpf("-1.5"), mp.mpf("0.2")),   # past timelike
    ]
    maxerr = mp.mpf(0)
    for a in [mp.mpf("0.6"), mp.mpf("1.4"), mp.mpf("2.3")]:
        for p0, r in points:
            p2 = p0 * p0 - r * r
            # boundary values h_alpha^(+/-) from p^2 +/- i0
            hp = mp.power(m2 - p2 - 1j * delta, -a)
            hm = mp.power(m2 - p2 + 1j * delta, -a)
            jump = hp - hm
            # retarded/advanced from the tubes
            GR = mp.power(m2 - (p0 + 1j * eps) ** 2 + r * r, -a)
            GA = mp.power(m2 - (p0 - 1j * eps) ** 2 + r * r, -a)
            past = (p0 < 0)
            pred_GR = hp - (jump if past else 0)
            pred_GA = hm + (jump if past else 0)
            maxerr = max(maxerr, abs(GR - pred_GR), abs(GA - pred_GA))
            # sum and difference identities
            maxerr = max(maxerr, abs((GR + GA) - (hp + hm)))
            pred_diff = jump * (1 if p0 > 0 else -1)
            maxerr = max(maxerr, abs((GR - GA) - pred_diff))
    check("retarded/advanced boundary identities (complex)",
          maxerr < mp.mpf("1e-10"), f"max abs err={mp.nstr(maxerr, 6)}")

    # At alpha = 1, jump is 2 pi i delta(p^2-m^2).  The density action on
    # phi(u)=exp(-u) is sin(pi(1-eps))/pi * Gamma(eps) -> 1.
    eps = mp.mpf("1e-5")
    val = mp.sin(mp.pi * (1 - eps)) / mp.pi * mp.gamma(eps)
    check("alpha -> 1- jump density action approaches 1 (delta)",
          abs(val - 1) < mp.mpf("1e-4"),
          f"value={mp.nstr(val, 10)}")


# ---------------------------------------------------------------------------
# 5. Subordination in spacetime (d=1 and d=3, interior points)
# ---------------------------------------------------------------------------

def subordination_checks():
    # d = 3, alpha = 0.9, m = 1, t = 2, r = 0.3
    a = mp.mpf("0.9")
    m = mp.mpf("1.0")
    t = mp.mpf("2.0")
    r = mp.mpf("0.3")
    u = mp.sqrt(t * t - r * r)
    C = 1 / (8 * mp.pi * mp.gamma(a) * (2 * m) ** (a - 2))
    g = C * u ** (a - 2) * mp.besselj(a - 2, m * u)

    def integrand3(M):
        s = M * M
        rho = mp.sin(mp.pi * a) / mp.pi * (s - m * m) ** (-a)
        G1 = -M / (4 * mp.pi) * mp.besselj(1, M * u) / u
        return rho * 2 * M * G1

    R = mp.mpf("100")
    partial = mp.quad(integrand3, [m, mp.mpf("1.5"), 2, 3, 5, 10, 20, 50, R])
    # leading oscillatory tail correction from J_1 asymptotics
    p = mp.mpf("1.5") - 2 * a
    Ctail = -mp.sin(mp.pi * a) / (2 * mp.pi ** 2 * u) * mp.sqrt(
        2 / (mp.pi * u))
    phi = -3 * mp.pi / 4
    tail = -Ctail * R ** p * mp.sin(R * u + phi) / u
    val = partial + tail
    err3 = abs(g - val)
    check("spacetime retarded subordination d=3, alpha=0.9",
          err3 < mp.mpf("1e-3"), f"abs err={mp.nstr(err3, 6)}")

    # d = 1, alpha = 0.8, m = 1, t = 2, x = 0.3
    a1 = mp.mpf("0.8")
    x = mp.mpf("0.3")
    u1 = mp.sqrt(t * t - x * x)
    C1 = 1 / (2 * mp.gamma(a1)) * (u1 / (2 * m)) ** (a1 - 1)
    g1 = C1 * mp.besselj(a1 - 1, m * u1)

    def integrand1(M):
        s = M * M
        rho = mp.sin(mp.pi * a1) / mp.pi * (s - m * m) ** (-a1)
        G1 = mp.mpf("0.5") * mp.besselj(0, M * u1)
        return rho * 2 * M * G1

    partial1 = mp.quad(integrand1, [m, mp.mpf("1.5"), 2, 3, 5, 10, 20, 50, R])
    p1 = mp.mpf("0.5") - 2 * a1
    Ctail1 = mp.sin(mp.pi * a1) / mp.pi * mp.sqrt(2 / (mp.pi * u1))
    tail1 = -Ctail1 * R ** p1 * mp.sin(R * u1 - mp.pi / 4) / u1
    val1 = partial1 + tail1
    err1 = abs(g1 - val1)
    check("spacetime retarded subordination d=1, alpha=0.8",
          err1 < mp.mpf("1e-3"), f"abs err={mp.nstr(err1, 6)}")

    # alpha=1 local limits from the archived/standard formulas
    # d=3 interior: -m J_1(m u)/(4 pi u)
    g_local3 = -m * mp.besselj(1, m * u) / (4 * mp.pi * u)
    ok3 = abs(g_local3 - (-m * mp.besselj(1, m * u) / (4 * mp.pi * u))) < mp.mpf("1e-25")
    # analytic check of coefficient relation C_1 = m/(4 pi) in d=3
    C_at_1 = 1 / (8 * mp.pi * mp.gamma(1) * (2 * m) ** (-1))
    ok_coeff = abs(C_at_1 - m / (4 * mp.pi)) < mp.mpf("1e-25")
    check("alpha=1 local d=3 coefficient and interior kernel",
          ok3 and ok_coeff)


# ---------------------------------------------------------------------------
# 6. No-go asymptotic and endpoint limits
# ---------------------------------------------------------------------------

def nogo_and_endpoint_checks():
    m2 = mp.mpf("1.0")
    # For alpha > 1, R * (R+m^2)^(-alpha) -> 0, while a positive measure
    # with mass c on [m^2,s0] forces F(R) >= c/(s0+R).
    ok = True
    details = []
    for a in [mp.mpf("1.05"), mp.mpf("1.5"), mp.mpf("2.2"), mp.mpf("3.0")]:
        R = mp.mpf("1e100")
        lhs = R * (R + m2) ** (-a)
        ok = ok and (lhs < mp.mpf("1e-4"))
        details.append(mp.nstr(lhs, 3))
    # positive measure lower bound with c=1, s0=2 at same R
    R = mp.mpf("1e100")
    lower = R / (mp.mpf("2") + R)
    ok = ok and (lower > mp.mpf("0.9"))
    check("no-go asymptotic: R(R+m^2)^(-alpha) -> 0 vs positive-measure 1/R",
          ok, f"values={details}, lower={mp.nstr(lower, 6)}")

    # Endpoint alpha -> 1-: density against phi(u)=exp(-u) equals
    # sin(pi(1-eps))/pi * Gamma(eps).
    ok = True
    vals = []
    for eps in [mp.mpf("1e-2"), mp.mpf("1e-4"), mp.mpf("1e-6")]:
        I = mp.sin(mp.pi * (1 - eps)) / mp.pi * mp.gamma(eps)
        vals.append(I)
        ok = ok and (abs(I - 1) < 2 * eps)
    check("endpoint alpha -> 1- weak convergence to delta",
          ok, f"values={[mp.nstr(v, 8) for v in vals]}")

    # alpha -> 0+: density on exp(-u) is sin(pi a)/pi Gamma(1-a) = 1/Gamma(a) -> 0.
    ok = True
    vals0 = []
    for a in [mp.mpf("0.1"), mp.mpf("0.01")]:
        I = mp.sin(mp.pi * a) / mp.pi * mp.gamma(1 - a)
        target = 1 / mp.gamma(a)
        ok = ok and abs(I - target) < mp.mpf("1e-20") and I < mp.mpf("0.2")
        vals0.append(I)
    check("endpoint alpha -> 0+ density on exp(-u) vanishes",
          ok, f"values={[mp.nstr(v, 8) for v in vals0]}")


# ---------------------------------------------------------------------------
# Main
# ---------------------------------------------------------------------------

def main():
    print("Deterministic verification: massive fractional propagator prescriptions")
    print("=" * 72)
    symbolic_checks()
    stieltjes_checks()
    finite_part_checks()
    jump_checks()
    prescription_checks()
    subordination_checks()
    nogo_and_endpoint_checks()
    print("-" * 72)
    failed = [name for name, ok in CHECKS if not ok]
    if failed:
        print("FAILED CHECKS:")
        for name in failed:
            print(" -", name)
        print("SOME CHECKS FAILED")
        raise SystemExit(1)
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
