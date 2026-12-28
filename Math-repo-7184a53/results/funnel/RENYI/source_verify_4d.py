#!/usr/bin/env python3
"""Deterministic verification for the sharp Renyi concavity threshold on D_4."""

from fractions import Fraction
import mpmath as mp
import sympy as sp

mp.mp.dps = 80


def B(n, L):
    x = mp.e ** L
    return 2 * (n - 1) * x / (x + n - 1) ** 2


def B4(L):
    return B(4, L)


def psi(L, tau):
    return B4(L) * (mp.cosh(tau * L) - 1)


def dpsi_dL(L, tau):
    x = mp.e ** L
    return B4(L) * (
        (3 - x) / (x + 3) * (mp.cosh(tau * L) - 1)
        + tau * mp.sinh(tau * L)
    )


def d2psi_dL2(L, tau):
    # Derivative of dpsi_dL, used only as a sanity check at an interior maximum.
    x = mp.e ** L
    b = B4(L)
    r = (3 - x) / (x + 3)
    dr = -6 * x / (x + 3) ** 2
    c = mp.cosh(tau * L) - 1
    s = mp.sinh(tau * L)
    return b * (
        dr * c
        + 2 * r * tau * s
        + tau ** 2 * c
    )


def M_at(tau, guess=None):
    # Find the unique critical point L>0 of psi_tau by deterministic bisection.
    a, b = mp.mpf("0.05"), mp.mpf("9")
    fa, fb = dpsi_dL(a, tau), dpsi_dL(b, tau)
    assert fa > 0 and fb < 0
    # A coarse grid supplies a bracket in case the derivative is not monotone
    # far from the maximum.
    N = 128
    prev_L, prev_v = a, fa
    bracket = None
    for j in range(1, N + 1):
        L = a + (b - a) * mp.mpf(j) / N
        v = dpsi_dL(L, tau)
        if prev_v > 0 and v <= 0:
            bracket = (prev_L, L)
            break
        prev_L, prev_v = L, v
    assert bracket is not None
    lo, hi = bracket
    flo = dpsi_dL(lo, tau)
    for _ in range(330):
        mid = (lo + hi) / 2
        fm = dpsi_dL(mid, tau)
        if flo * fm <= 0:
            hi = mid
        else:
            lo = mid
            flo = fm
    L_opt = (lo + hi) / 2
    return psi(L_opt, tau), L_opt


def Q_simplex(p, alpha):
    return sum(x ** alpha for x in p) * sum(x ** (2 - alpha) for x in p)


def Q_branch(u, m, k, alpha):
    return ((m * u ** alpha + k) * (m * u ** (2 - alpha) + k)) / (m * u + k) ** 2


def S_classical(p, alpha):
    return mp.log(sum(x ** alpha for x in p)) / (1 - alpha)


def second_logq_direction(p, v, alpha):
    """D^2(log q_alpha)_p(v,v) for p_i>0 and sum(v)=0."""
    q = sum(x ** alpha for x in p)
    term1 = alpha * (alpha - 1) / q * sum(
        p[i] ** (alpha - 2) * v[i] ** 2 for i in range(len(p))
    )
    term2 = alpha ** 2 / q ** 2 * (
        sum(p[i] ** (alpha - 1) * v[i] for i in range(len(p)))
    ) ** 2
    return term1 - term2


def explicit_direction(p, alpha):
    b = 2 - alpha
    qb = sum(x ** b for x in p) if b != 0 else mp.mpf(len(p))
    return [x - (x ** b if b != 0 else mp.mpf(1)) / qb for x in p], qb


def assert_close(name, a, b, tol=mp.mpf("1e-55")):
    err = abs(a - b)
    assert err <= tol, f"{name}: |{a} - {b}| = {err} > {tol}"
    print(f"[OK] {name}: error = {mp.nstr(err, 5)}")


def assert_true(name, cond):
    assert cond, f"FAILED: {name}"
    print(f"[OK] {name}")


print("=== 1. Symbolic identities ===")

# Hessian formula for f = log(sum p_i^alpha).
alpha = sp.symbols("alpha", positive=True)
ps = list(sp.symbols("p1:5", positive=True))
vs = list(sp.symbols("v1:5"))
q = sum(p ** alpha for p in ps)
f = sp.log(q)
H = sum(
    sp.diff(f, ps[i], ps[j]) * vs[i] * vs[j]
    for i in range(4)
    for j in range(4)
)
H_expected = (
    alpha * (alpha - 1) / q * sum(ps[i] ** (alpha - 2) * vs[i] ** 2 for i in range(4))
    - alpha ** 2 / q ** 2 * (sum(ps[i] ** (alpha - 1) * vs[i] for i in range(4))) ** 2
)
assert sp.simplify(sp.expand(H - H_expected)) == 0
print("[OK] symbolic Hessian formula (2.1) in dimension 4")

# Hyperbolic normal forms: numerator minus denominator for (m,k)=(1,n-1), u=e^L.
x, s, k, Lsym, tausym, nsym = sp.symbols("x s k L tau n", positive=True)
num = (x * s + k) * (x / s + k)
den = (x + k) ** 2
assert sp.simplify(sp.expand(num - (den + k * x * (s + 1 / s - 2)))) == 0
print("[OK] symbolic branch numerator identity (s=e^{tau L}, k=n-1)")

for nn in (2, 3, 4):
    Qe = (
        (sp.exp(Lsym) ** (1 + tausym) + nn - 1)
        * (sp.exp(Lsym) ** (1 - tausym) + nn - 1)
        / (sp.exp(Lsym) + nn - 1) ** 2
    )
    Be = 1 + 2 * (nn - 1) * sp.exp(Lsym) / (sp.exp(Lsym) + nn - 1) ** 2 * (
        sp.cosh(tausym * Lsym) - 1
    )
    assert sp.simplify(sp.expand_complex(Qe - Be).rewrite(sp.exp)) == 0
print("[OK] symbolic hyperbolic branch formulas for n=2,3,4")

# (2,2) branch equals (1,1) branch.
u, ts = sp.symbols("u t", positive=True)
Q11 = (u ** (1 + ts) + 1) * (u ** (1 - ts) + 1) / (u + 1) ** 2
Q22 = (2 * u ** (1 + ts) + 2) * (2 * u ** (1 - ts) + 2) / (2 * u + 2) ** 2
assert sp.simplify(Q22 - Q11) == 0
print("[OK] symbolic identity Q_{2,2}(u)=Q_{1,1}(u)")

# Comparison identities B4-B2 and B4-B3.
B4x = 6 * x / (x + 3) ** 2
B3x = 4 * x / (x + 2) ** 2
B2x = 2 * x / (x + 1) ** 2
assert sp.simplify((B4x - B2x) - 4 * x * (x ** 2 - 3) / ((x + 1) ** 2 * (x + 3) ** 2)) == 0
assert sp.simplify((B4x - B3x) - 2 * x * (x ** 2 - 6) / ((x + 2) ** 2 * (x + 3) ** 2)) == 0
print("[OK] symbolic comparisons B4-B2 and B4-B3")

# B_n^+ - B_n^- sign numerator.
Bp = 2 * (nsym - 1) * x / (x + nsym - 1) ** 2
Bm = 2 * (nsym - 1) * x / (1 + (nsym - 1) * x) ** 2
assert sp.factor(sp.together(Bp - Bm).as_numer_denom()[0]) == 2 * nsym * x * (nsym - 2) * (nsym - 1) * (x - 1) * (x + 1)
print("[OK] symbolic sign of B_n^+ - B_n^-")

print("\n=== 2. Endpoint system and constants ===")

L_star, tau_star = mp.findroot(
    lambda L, tau: (psi(L, tau) - tau, dpsi_dL(L, tau)),
    (mp.mpf("3.4449"), mp.mpf("0.6811")),
)
alpha_star = 1 + tau_star
u_star = mp.e ** L_star

assert_true("0 < tau* < 1", 0 < tau_star < 1)
assert_true("L* > log 3", L_star > mp.log(3))
assert_close("psi(L*, tau*) = tau*", psi(L_star, tau_star), tau_star, mp.mpf("1e-60"))
assert_close("dpsi/dL(L*, tau*) = 0", dpsi_dL(L_star, tau_star), mp.mpf(0), mp.mpf("1e-60"))
assert_true("second derivative in L is negative at L*", d2psi_dL2(L_star, tau_star) < 0)

expected_tau = mp.mpf("0.68109425424589508326557613878301689693323004785994824411800733375803447211840829")
assert_close("tau* matches 80-digit value", tau_star, expected_tau, mp.mpf("1e-70"))

print(f"    L*      = {mp.nstr(L_star, 45)}")
print(f"    u*      = {mp.nstr(u_star, 45)}")
print(f"    tau*    = {mp.nstr(tau_star, 45)}")
print(f"    alpha*  = {mp.nstr(alpha_star, 45)}")

p_star = [u_star / (u_star + 3)] + [mp.mpf(1) / (u_star + 3)] * 3
assert_close("p* sums to one", sum(p_star), mp.mpf(1), mp.mpf("1e-70"))
assert_close("Q_{alpha*}(p*) = alpha*", Q_simplex(p_star, alpha_star), alpha_star, mp.mpf("1e-60"))

# Rigorous coarse bracket from the proof (numerically checked) and tight numerical bracket.
assert_true("tau* in (1/8, 3/4)", mp.mpf(1) / 8 < tau_star < mp.mpf(3) / 4)
M_lo, L_lo = M_at(mp.mpf("0.68109"))
M_hi, L_hi = M_at(mp.mpf("0.68110"))
assert_true("M(0.68109) < 0.68109", M_lo < mp.mpf("0.68109"))
assert_true("M(0.68110) > 0.68110", M_hi > mp.mpf("0.68110"))
print(f"    M(0.68109)-0.68109 = {mp.nstr(M_lo - mp.mpf('0.68109'), 10)}")
print(f"    M(0.68110)-0.68110 = {mp.nstr(M_hi - mp.mpf('0.68110'), 10)}")
assert_true("0.68109 < tau* < 0.68110", mp.mpf("0.68109") < tau_star < mp.mpf("0.68110"))

# Small-tau and trial-point checks.
M_125, _ = M_at(mp.mpf("0.125"))
assert_true("M(1/8) < 1/8 (small-tau sign)", M_125 < mp.mpf("0.125"))
assert_true("psi(4,3/4) > 3/4 (trial bound)", psi(mp.mpf(4), mp.mpf("0.75")) > mp.mpf("0.75"))
M_075, L_075 = M_at(mp.mpf("0.75"))
assert_true("M(3/4) > 3/4", M_075 > mp.mpf("0.75"))
print(f"    M(3/4) = {mp.nstr(M_075, 30)} at L = {mp.nstr(L_075, 20)}")

print("\n=== 3. Branch comparison and branch formulas ===")

for xval in [mp.mpf("2.7"), mp.mpf("3"), mp.mpf("6"), mp.mpf("31.3415"), mp.mpf("100")]:
    assert_true(f"B2({xval}) <= B4({xval})", 2 * xval / (xval + 1) ** 2 <= 6 * xval / (xval + 3) ** 2)
    assert_true(f"B3({xval}) <= B4({xval})", 4 * xval / (xval + 2) ** 2 <= 6 * xval / (xval + 3) ** 2)

for nn in [2, 3, 4]:
    for Lval in [mp.mpf("0.1"), mp.mpf("0.7"), mp.mpf("1.0"), mp.mpf("3.0"), mp.mpf("8.0")]:
        xval = mp.e ** Lval
        Bplus = 2 * (nn - 1) * xval / (xval + nn - 1) ** 2
        Bminus = 2 * (nn - 1) * xval / (1 + (nn - 1) * xval) ** 2
        assert_true(f"B_{nn}^- <= B_{nn}^+ at L={Lval}", Bminus <= Bplus + mp.mpf("1e-70"))

for tauval in [mp.mpf("0.2"), mp.mpf("0.5"), mp.mpf("0.65"), mp.mpf("0.681")]:
    for Lval in [mp.mpf("0"), mp.mpf("0.3"), mp.mpf("0.9"), mp.mpf("1.2"), mp.mpf("3.4")]:
        for nn in [2, 3]:
            assert_true(
                f"lower branch n={nn}, tau={tauval}, L={Lval}",
                B(nn, Lval) * (mp.cosh(tauval * Lval) - 1) <= tauval + mp.mpf("1e-70"),
            )

# Exact branch formula checks, both u>1 and u<1 for (1,2),(1,3).
for tauval in [mp.mpf("0.3"), mp.mpf("0.6")]:
    al = 1 + tauval
    for uval in [mp.mpf("0.03"), mp.mpf("0.4"), mp.mpf("1"), mp.mpf("2.5"), mp.mpf("31.3")]:
        # (1,1) and (2,2)
        Lval = abs(mp.log(uval))
        expected = 1 + B(2, Lval) * (mp.cosh(tauval * Lval) - 1)
        assert_close(f"Q11 tau={tauval},u={uval}", Q_branch(uval, 1, 1, al), expected)
        assert_close(f"Q22 tau={tauval},u={uval}", Q_branch(uval, 2, 2, al), expected)
        # (1,2),(1,3): equality for u>=1, upper bound by B_n^+ for u<1
        for nn in [3, 4]:
            xx = mp.e ** abs(mp.log(uval))
            if uval >= 1:
                expected = 1 + B(nn, mp.log(uval)) * (mp.cosh(tauval * mp.log(uval)) - 1)
                assert_close(f"Q1,{nn-1} tau={tauval},u={uval}", Q_branch(uval, 1, nn - 1, al), expected)
            else:
                Lval = -mp.log(uval)
                Bminus = 2 * (nn - 1) * mp.e ** Lval / (1 + (nn - 1) * mp.e ** Lval) ** 2
                expected = 1 + Bminus * (mp.cosh(tauval * Lval) - 1)
                assert_close(f"Q1,{nn-1} (u<1) tau={tauval},u={uval}", Q_branch(uval, 1, nn - 1, al), expected)

print("\n=== 4. Hessian criterion and explicit counterexamples ===")

# Sample points: sign(Q-alpha) controls the tangent Hessian.
sample_cases = [
    ([mp.mpf("0.55"), mp.mpf("0.25"), mp.mpf("0.15"), mp.mpf("0.05")], mp.mpf("1.5")),
    ([mp.mpf("0.7"), mp.mpf("0.2"), mp.mpf("0.07"), mp.mpf("0.03")], mp.mpf("1.4")),
    ([mp.mpf("0.8"), mp.mpf("0.1"), mp.mpf("0.07"), mp.mpf("0.03")], mp.mpf("1.65")),
]
for idx, (p, al) in enumerate(sample_cases, 1):
    Q = Q_simplex(p, al)
    v, qb = explicit_direction(p, al)
    D2f = second_logq_direction(p, v, al)
    formula = (
        (sum(x ** al for x in p) - 1 / qb)
        * al
        / (sum(x ** al for x in p) ** 2 * qb)
        * (al - Q)
    )
    assert_close(f"case {idx}: explicit direction formula", D2f, formula, mp.mpf("1e-55"))
    assert_true(f"case {idx}: sign(D2f) matches sign(alpha-Q)", (Q <= al and D2f >= -mp.mpf("1e-55")) or (Q > al and D2f < 0))
    print(f"    case {idx}: Q = {mp.nstr(Q, 18)}, alpha = {al}, D2f(v,v) = {mp.nstr(D2f, 12)}")

# Threshold-failure at alpha=1.6812, rational p=(10/11,1/33,1/33,1/33).
al_16812 = mp.mpf("1.6812")
p_16812 = [mp.mpf(10) / 11, mp.mpf(1) / 33, mp.mpf(1) / 33, mp.mpf(1) / 33]
Q_16812 = Q_simplex(p_16812, al_16812)
assert_true("Q_{1.6812}(10/11,1/33,1/33,1/33) > 1.6812", Q_16812 > al_16812)
v_16812, qb_16812 = explicit_direction(p_16812, al_16812)
D2f_16812 = second_logq_direction(p_16812, v_16812, al_16812)
assert_true("S'' along explicit direction at alpha=1.6812 > 0", -D2f_16812 / (al_16812 - 1) > 0)
print(f"    Q_1.6812 - alpha = {mp.nstr(Q_16812 - al_16812, 20)}")

# alpha=2 exact rational counterexample.
al_2 = mp.mpf(2)
p_2 = [mp.mpf(97) / 100, mp.mpf(1) / 100, mp.mpf(1) / 100, mp.mpf(1) / 100]
q2 = sum(x ** 2 for x in p_2)
assert_close("q_2(p^(2)) = 9412/10000", q2, mp.mpf(9412) / 10000, mp.mpf("1e-60"))
Q_2 = 4 * q2
assert_close("Q_2(p^(2)) = 3.7648", Q_2, mp.mpf("3.7648"), mp.mpf("1e-60"))
assert_true("Q_2(p^(2)) > 2", Q_2 > 2)
v_2, _ = explicit_direction(p_2, al_2)
D2f_2 = second_logq_direction(p_2, v_2, al_2)
assert_true("S'' along explicit direction at alpha=2 > 0", D2f_2 < 0)
print(f"    Q_2 = {mp.nstr(Q_2, 20)}, D2f(v,v) = {mp.nstr(D2f_2, 15)}")

# alpha=2.5 small-epsilon family.
al_25 = mp.mpf("2.5")
eps = mp.mpf("1e-4")
p_25 = [1 - 3 * eps, eps, eps, eps]
Q_25 = Q_simplex(p_25, al_25)
assert_true("Q_{2.5}(1-3eps,eps,eps,eps) > 2.5 for eps=1e-4", Q_25 > al_25)
v_25, _ = explicit_direction(p_25, al_25)
D2f_25 = second_logq_direction(p_25, v_25, al_25)
assert_true("S'' along explicit direction at alpha=2.5 > 0", D2f_25 < 0)
print(f"    Q_2.5 = {mp.nstr(Q_25, 20)}, D2f(v,v) = {mp.nstr(D2f_25, 15)}")

# Above-threshold branch at tau=0.7 (alpha=1.7).
M_17, L_17 = M_at(mp.mpf("0.7"))
assert_true("M(0.7) > 0.7", M_17 > mp.mpf("0.7"))
u_17 = mp.e ** L_17
p_17 = [u_17 / (u_17 + 3)] + [mp.mpf(1) / (u_17 + 3)] * 3
Q_17 = Q_simplex(p_17, mp.mpf("1.7"))
assert_true("Q_{1.7}(p0) > 1.7 from M(0.7)>0.7", Q_17 > mp.mpf("1.7"))
print(f"    M(0.7) = {mp.nstr(M_17, 25)}, Q_1.7(p0)-1.7 = {mp.nstr(Q_17 - mp.mpf('1.7'), 15)}")

# Below-threshold deterministic grid sanity check at tau=0.5 (alpha=1.5).
al_15 = mp.mpf("1.5")
max_grid = mp.mpf(0)
grid = [mp.mpf(i) / 20 for i in range(1, 20)]
for a1 in grid:
    for a2 in grid:
        for a3 in grid:
            a4 = 1 - a1 - a2 - a3
            if a4 > 0:
                p = [a1, a2, a3, a4]
                val = Q_simplex(p, al_15)
                if val > max_grid:
                    max_grid = val
assert_true("grid maximum of Q_{1.5} <= 1.5", max_grid <= mp.mpf("1.5"))
print(f"    grid max Q_1.5 = {mp.nstr(max_grid, 20)} <= 1.5")

print("\n=== 5. Summary ===")
print(f"tau_4   = {mp.nstr(tau_star, 50)}")
print(f"alpha_4 = {mp.nstr(alpha_star, 50)}")
print(f"L*      = {mp.nstr(L_star, 50)}")
print(f"p*      = ({mp.nstr(p_star[0], 25)}, {mp.nstr(p_star[1], 25)}, {mp.nstr(p_star[2], 25)}, {mp.nstr(p_star[3], 25)})")
print("ALL CHECKS PASSED")
