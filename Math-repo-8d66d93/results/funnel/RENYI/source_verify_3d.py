#!/usr/bin/env python3
"""Deterministic verification for the sharp Renyi concavity threshold on D_3."""

from fractions import Fraction
import mpmath as mp
import sympy as sp

mp.mp.dps = 70


def B(L):
    x = mp.e ** L
    return 4 * x / (x + 2) ** 2


def psi(L, tau):
    return B(L) * (mp.cosh(tau * L) - 1)


def dpsi_dL(L, tau):
    x = mp.e ** L
    return B(L) * (
        (2 - x) / (x + 2) * (mp.cosh(tau * L) - 1)
        + tau * mp.sinh(tau * L)
    )


def Q_two(u, alpha):
    beta = 2 - alpha
    return ((u ** alpha + 2) * (u ** beta + 2)) / (u + 2) ** 2


def Q_simplex(p, alpha):
    return sum(x ** alpha for x in p) * sum(x ** (2 - alpha) for x in p)


def S_classical(p, alpha):
    if alpha == 1:
        return -sum(x * mp.log(x) for x in p if x > 0)
    return mp.log(sum(x ** alpha for x in p)) / (1 - alpha)


def second_S_direction(p, v, alpha):
    """d^2/dt^2 S(p+t v) at t=0, for p_i>0 and sum(v)=0."""
    q = sum(x ** alpha for x in p)
    term1 = alpha * (alpha - 1) / q * sum(
        p[i] ** (alpha - 2) * v[i] ** 2 for i in range(3)
    )
    term2 = alpha ** 2 / q ** 2 * (
        sum(p[i] ** (alpha - 1) * v[i] for i in range(3))
    ) ** 2
    fpp = term1 - term2
    return -fpp / (alpha - 1), fpp


def assert_close(name, a, b, tol=mp.mpf('1e-50')):
    err = abs(a - b)
    assert err <= tol, f"{name}: |{a} - {b}| = {err} > {tol}"
    print(f"[OK] {name}: error = {mp.nstr(err, 5)}")


def assert_true(name, cond):
    assert cond, f"FAILED: {name}"
    print(f"[OK] {name}")


print("=== 1. Endpoint system and constants ===")

# Solve the stationarity + threshold system (7.2).
L_star, tau_star = mp.findroot(
    lambda L, tau: (
        psi(L, tau) - tau,
        dpsi_dL(L, tau),
    ),
    (mp.mpf("3.633"), mp.mpf("0.8092")),
)
alpha_star = 1 + tau_star
u_star = mp.e ** L_star

assert_true("L* > log 2", L_star > mp.log(2))
assert_true("0 < tau* < 1", 0 < tau_star < 1)
assert_close("psi(L*, tau*) = tau*", psi(L_star, tau_star), tau_star, mp.mpf('1e-55'))
assert_close("dpsi/dL(L*, tau*) = 0", dpsi_dL(L_star, tau_star), mp.mpf(0), mp.mpf('1e-50'))

expected_alpha = mp.mpf("1.8092052676588483046255059862868305765265333470345165971694")
assert_close("alpha* matches 50-digit value", alpha_star, expected_alpha, mp.mpf('1e-45'))

print(f"    L*      = {mp.nstr(L_star, 40)}")
print(f"    u*      = {mp.nstr(u_star, 40)}")
print(f"    tau*    = {mp.nstr(tau_star, 40)}")
print(f"    alpha*  = {mp.nstr(alpha_star, 40)}")

p_star = [u_star / (u_star + 2), mp.mpf(1) / (u_star + 2), mp.mpf(1) / (u_star + 2)]
assert_close("p* sums to one", sum(p_star), mp.mpf(1), mp.mpf('1e-60'))
assert_close("Q_alpha*(p*) = alpha*", Q_simplex(p_star, alpha_star), alpha_star, mp.mpf('1e-50'))
print(f"    p*      = ({mp.nstr(p_star[0], 25)}, {mp.nstr(p_star[1], 25)}, {mp.nstr(p_star[2], 25)})")

# Bracket tau* using the sign of M(tau) - tau.
def M_at(tau):
    L_opt = mp.findroot(lambda L: dpsi_dL(L, tau), mp.mpf("3.63"))
    return psi(L_opt, tau), L_opt

M_08092, L_08092 = M_at(mp.mpf("0.8092"))
M_08093, L_08093 = M_at(mp.mpf("0.8093"))
assert_true("M(0.8092) < 0.8092", M_08092 < mp.mpf("0.8092"))
assert_true("M(0.8093) > 0.8093", M_08093 > mp.mpf("0.8093"))
print(f"    M(0.8092)-0.8092 = {mp.nstr(M_08092 - mp.mpf('0.8092'), 8)}")
print(f"    M(0.8093)-0.8093 = {mp.nstr(M_08093 - mp.mpf('0.8093'), 8)}")

print("\n=== 2. Global one-variable checks ===")
M_080, L_080 = M_at(mp.mpf("0.8"))
M_081, L_081 = M_at(mp.mpf("0.81"))
assert_true("M(0.8) < 0.8", M_080 < mp.mpf("0.8"))
assert_true("M(0.81) > 0.81", M_081 > mp.mpf("0.81"))
print(f"    M(0.8) = {mp.nstr(M_080, 30)}")
print(f"    M(0.81) = {mp.nstr(M_081, 30)}")

# The exact M(1)=2 formula: psi(L,1) = 2 (x-1)^2/(x+2)^2 < 2 and -> 2.
for Lval in [mp.mpf("0.1"), mp.mpf("1"), mp.mpf("3"), mp.mpf("8")]:
    xx = mp.e ** Lval
    lhs = psi(Lval, mp.mpf(1))
    rhs = 2 * (xx - 1) ** 2 / (xx + 2) ** 2
    assert_close(f"psi({Lval},1) formula", lhs, rhs, mp.mpf('1e-60'))
    assert_true(f"psi({Lval},1) < 2", lhs < 2)
limit_val = mp.limit(lambda L: psi(L, mp.mpf(1)), mp.inf)
assert_close("lim_{L->inf} psi(L,1) = 2", limit_val, mp.mpf(2), mp.mpf('1e-40'))

print("\n=== 3. Hessian criterion and boundary binary bound ===")
# Exact algebraic Hessian criterion at several interior points.
test_cases = [
    ([mp.mpf("0.7"), mp.mpf("0.2"), mp.mpf("0.1")], mp.mpf("1.8")),
    ([mp.mpf("0.5"), mp.mpf("0.3"), mp.mpf("0.2")], mp.mpf("1.5")),
    ([mp.mpf("0.8"), mp.mpf("0.15"), mp.mpf("0.05")], mp.mpf("1.81")),
]
for idx, (p, alpha) in enumerate(test_cases, 1):
    q_alpha = sum(x ** alpha for x in p)
    q_beta = sum(x ** (2 - alpha) for x in p)
    Q = q_alpha * q_beta
    min_quot = alpha / (q_alpha ** 2 * q_beta) * (alpha - Q)
    # Directly compute the tangent quadratic form at a basis direction v=(2,-1,-1)
    # and one more v=(0,1,-1); PSD iff Q<=alpha.
    s_direct, fpp = second_S_direction(p, [mp.mpf(2), mp.mpf(-1), mp.mpf(-1)], alpha)
    # Check formula for the minimum Rayleigh quotient by solving a generalized eigenproblem
    # numerically in mpmath via explicit 2x2 basis v1=(1,-1,0), v2=(1,1,-2).
    basis = [[mp.mpf(1), mp.mpf(-1), mp.mpf(0)], [mp.mpf(1), mp.mpf(1), mp.mpf(-2)]]
    const = alpha * (alpha - 1) / q_alpha
    # Quadratic form matrices in basis:
    def form(v):
        return (
            const * sum(p[i] ** (alpha - 2) * v[i] ** 2 for i in range(3))
            - alpha ** 2 / q_alpha ** 2 * sum(p[i] ** (alpha - 1) * v[i] for i in range(3)) ** 2
        )
    a11, a12, a22 = form(basis[0]), form([basis[0][i] + basis[1][i] for i in range(3)]) - form(basis[0]) - form(basis[1]), form(basis[1])
    # note above cross formula: form(v1+v2)-form(v1)-form(v2)=2B(v1,v2); matrix entries use B
    b12 = (a12 / 2)
    # Eigenvalues of [[a11,2b12?]] careful; use direct matrix with bilinear entries B(v1,v2)
    mat11 = form(basis[0])
    mat22 = form(basis[1])
    mat12 = (form([basis[0][i] + basis[1][i] for i in range(3)]) - mat11 - mat22) / 2
    tr = mat11 + mat22
    det = mat11 * mat22 - mat12 ** 2
    disc = mp.sqrt(max(mp.mpf(0), tr ** 2 - 4 * det))
    eig_min = (tr - disc) / 2
    # Direct minimum formula normalizes by sum p^(alpha-2) v^2, not v norm; so compare signs only.
    assert_true(
        f"case {idx}: sign(Q-alpha) matches Hessian definiteness",
        (Q <= alpha and eig_min >= -mp.mpf('1e-40')) or (Q > alpha and eig_min < 0),
    )
    if Q <= alpha:
        print(f"    case {idx}: Q={mp.nstr(Q,18)} <= alpha={alpha}, min Hessian eig={mp.nstr(eig_min,8)}")
    else:
        print(f"    case {idx}: Q={mp.nstr(Q,18)} > alpha={alpha}, min Hessian eig={mp.nstr(eig_min,8)}")

# Binary boundary bound (4.5): cosh(tau t) <= 1 + tau + tau cosh(t).
for tau in [mp.mpf("0.2"), mp.mpf("0.5"), mp.mpf("0.8"), mp.mpf("0.95")]:
    for tval in [mp.mpf("0.01"), mp.mpf("0.5"), mp.mpf("2"), mp.mpf("6")]:
        diff = 1 + tau + tau * mp.cosh(tval) - mp.cosh(tau * tval)
        assert_true(f"binary bound tau={mp.nstr(tau,3)}, t={mp.nstr(tval,3)}", diff > 0)

print("\n=== 4. Explicit counterexamples above the threshold ===")
# alpha = 1.81, rational p=(19/20,1/40,1/40), direction v=(2,-1,-1).
alpha_181 = mp.mpf("1.81")
p_181 = [mp.mpf(19) / 20, mp.mpf(1) / 40, mp.mpf(1) / 40]
Q_181 = Q_simplex(p_181, alpha_181)
assert_true("Q_{1.81}(19/20,1/40,1/40) > 1.81", Q_181 > alpha_181)
Spp_181, fpp_181 = second_S_direction(p_181, [mp.mpf(2), mp.mpf(-1), mp.mpf(-1)], alpha_181)
assert_true("S'' along (2,-1,-1) > 0 at alpha=1.81", Spp_181 > 0)
print(f"    Q_1.81  = {mp.nstr(Q_181, 30)}")
print(f"    S''_1.81 = {mp.nstr(Spp_181, 20)}")

# alpha = 2, exact rational Q=2.8818 > 2.
p_2 = [mp.mpf(49) / 50, mp.mpf(1) / 100, mp.mpf(1) / 100]
q2 = sum(x ** 2 for x in p_2)
Q_2 = 3 * q2
assert_close("Q_2(p^(2)) = 2.8818", Q_2, mp.mpf("2.8818"), mp.mpf('1e-55'))
assert_true("Q_2(p^(2)) > 2", Q_2 > 2)
Spp_2, _ = second_S_direction(p_2, [mp.mpf(2), mp.mpf(-1), mp.mpf(-1)], mp.mpf(2))
assert_true("S'' along (2,-1,-1) > 0 at alpha=2", Spp_2 > 0)
print(f"    Q_2     = {mp.nstr(Q_2, 20)}")
print(f"    S''_2   = {mp.nstr(Spp_2, 20)}")

# alpha = 2.5, small epsilon.
alpha_25 = mp.mpf("2.5")
eps = mp.mpf("1e-4")
p_25 = [1 - 2 * eps, eps, eps]
Q_25 = Q_simplex(p_25, alpha_25)
assert_true("Q_{2.5}(1-2eps,eps,eps) > 2.5 for eps=1e-4", Q_25 > alpha_25)
Spp_25, _ = second_S_direction(p_25, [mp.mpf(2), mp.mpf(-1), mp.mpf(-1)], alpha_25)
assert_true("S'' along (2,-1,-1) > 0 at alpha=2.5", Spp_25 > 0)
print(f"    Q_2.5   = {mp.nstr(Q_25, 20)}")
print(f"    S''_2.5 = {mp.nstr(Spp_25, 20)}")

print("\n=== 5. Symbolic derivative factor check for Q_tau^two(u) ===")
u, tau = sp.symbols("u tau", positive=True)
alpha_s = 1 + tau
beta_s = 1 - tau
Q_s = ((u ** alpha_s + 2) * (u ** beta_s + 2)) / (u + 2) ** 2
num = sp.factor(sp.together(sp.diff(Q_s, u)).as_numer_denom()[0])
Bpoly = -beta_s * u ** alpha_s + alpha_s * u + 2 * alpha_s * u ** tau - 2 * beta_s
expected_num = 2 * u ** (1 - tau) * (u ** tau - 1) * Bpoly
assert_true("symbolic Q' factor identity", sp.simplify(num - expected_num) == 0)
print("    dQ/du numerator =", num)

print("\n=== 6. Deterministic sanity checks of classical concavity below threshold ===")
# Check concavity along a deterministic family of lines at alpha=1.8.
alpha_test = mp.mpf("1.8")
pairs = [
    ([mp.mpf("0.9"), mp.mpf("0.05"), mp.mpf("0.05")],
     [mp.mpf("0.1"), mp.mpf("0.45"), mp.mpf("0.45")]),
    ([mp.mpf("0.7"), mp.mpf("0.2"), mp.mpf("0.1")],
     [mp.mpf("0.2"), mp.mpf("0.3"), mp.mpf("0.5")]),
    ([mp.mpf("1"), mp.mpf("0"), mp.mpf("0")],
     [mp.mpf("0"), mp.mpf("1"), mp.mpf("0")]),
]
for idx, (p, qv) in enumerate(pairs, 1):
    for tval in [mp.mpf("0.25"), mp.mpf("0.5"), mp.mpf("0.75")]:
        r = [(1 - tval) * p[i] + tval * qv[i] for i in range(3)]
        lhs = S_classical(r, alpha_test)
        rhs = (1 - tval) * S_classical(p, alpha_test) + tval * S_classical(qv, alpha_test)
        assert_true(f"concavity alpha=1.8 pair {idx} t={tval}", lhs >= rhs - mp.mpf('1e-55'))

print("\n=== 7. Quantum-to-classical majorization sanity check ===")
# For two commuting states, equality; for random fixed Hermitian states, S(rho_t)>=S(w)>=average.
import numpy as np

rng = np.random.default_rng(20261227)


def random_dm():
    X = rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3))
    A = X @ X.conj().T
    return A / np.trace(A).real


def q_entropy_np(rho, alpha):
    w = np.linalg.eigvalsh(rho)
    w = np.clip(w, 0, None)
    return np.log(np.sum(w ** alpha)) / (1 - alpha)


for trial in range(5):
    rho = random_dm()
    sigma = random_dm()
    tt = 0.37
    mix = (1 - tt) * rho + tt * sigma
    lam_rho = np.sort(np.linalg.eigvalsh(rho))[::-1]
    lam_sigma = np.sort(np.linalg.eigvalsh(sigma))[::-1]
    wvec = (1 - tt) * lam_rho + tt * lam_sigma
    a_np = 1.8
    s_mix = q_entropy_np(mix, a_np)
    s_w = np.log(np.sum(wvec ** a_np)) / (1 - a_np)
    s_avg = (1 - tt) * q_entropy_np(rho, a_np) + tt * q_entropy_np(sigma, a_np)
    assert_true(f"trial {trial}: S(rho_t) >= S(w)", s_mix >= s_w - 1e-12)
    assert_true(f"trial {trial}: S(w) >= average", s_w >= s_avg - 1e-12)

print("\nALL CHECKS PASSED")
