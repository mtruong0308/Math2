#!/usr/bin/env python3
"""Deterministic verification for m4 report:
Complete positivity of the Frechet derivative of operator functions.
All checks are deterministic; no random numbers are used.
"""
import math
import numpy as np
import sympy as sp
from scipy.linalg import fractional_matrix_power, logm
from scipy.integrate import quad

passed = 0
failed = 0

def check(cond, msg):
    global passed, failed
    if bool(cond):
        passed += 1
        print(f"[PASS] {msg}")
    else:
        failed += 1
        print(f"[FAIL] {msg}")

def loewner(s, t, f, fp):
    if abs(s - t) < 1e-14:
        return fp(s)
    return (f(t) - f(s)) / (t - s)

print("=== Check 1: symbolic identity H'''(w) = beta(beta+1)(beta+2)(w^{beta-1}+w^{-beta-3}) > 0 ===")
w, beta = sp.symbols('w beta', positive=True)
H = w**(beta + 2) - w**(-beta) - (beta + 1) * (w**2 - 1)
H3 = sp.simplify(sp.diff(H, w, 3))
H3_expected = beta * (beta + 1) * (beta + 2) * (w**(beta - 1) + w**(-beta - 3))
diff = sp.simplify(H3 - H3_expected)
check(diff == 0, "symbolic third derivative matches expected positive formula")
# Check H(1)=H'(1)=H''(1)=0
check(sp.simplify(H.subs(w, 1)) == 0, "H(1)=0")
check(sp.simplify(sp.diff(H, w).subs(w, 1)) == 0, "H'(1)=0")
check(sp.simplify(sp.diff(H, w, 2).subs(w, 1)) == 0, "H''(1)=0")
# sample numerical positivity on w>1, beta>0
sample_ok = True
for b in [0.1, 0.5, 1.0, 2.5, 7.0]:
    for ww in [1.001, 1.1, 2.0, 10.0]:
        val = b * (b + 1) * (b + 2) * (ww**(b - 1) + ww**(-b - 3))
        if not (val > 0):
            sample_ok = False
check(sample_ok, "H''' positive on sample grid beta>0, w>=1")

print("=== Check 2: Loewner determinant negative for alpha > 1 ===")
alphas = [1.05, 1.1, 1.5, 2.0, 3.0]
s_grid = [0.1, 0.3, 1.0, 2.0, 5.0]
rel_grid = [1e-3, 1e-2, 0.1, 0.5, 1.0, 2.0, 10.0]
worst = -1e9
count_pairs = 0
all_neg = True
for a in alphas:
    for s in s_grid:
        for delta in rel_grid:
            t = s * (1.0 + delta)
            if t <= s:
                continue
            K = (t**a - s**a) / (t - s)
            det = (a * s**(a - 1)) * (a * t**(a - 1)) - K * K
            count_pairs += 1
            if det >= 0:
                all_neg = False
                print(f"  nonnegative det alpha={a}, s={s}, t={t}, det={det}")
            worst = max(worst, det)
check(all_neg, f"det L_alpha(s,t)<0 on {count_pairs} grid pairs (max det={worst:.3e})")

# Exact alpha=2 check: det = -(t-s)^2
s_sym, t_sym = sp.symbols('s t', positive=True)
K2 = (t_sym**2 - s_sym**2) / (t_sym - s_sym)
det2 = sp.simplify((2*s_sym)*(2*t_sym) - K2**2)
check(sp.simplify(det2 + (t_sym - s_sym)**2) == 0, "alpha=2 determinant equals -(t-s)^2 symbolically")

print("=== Check 3: finite-difference Frechet derivative equals Loewner/Schur formula ===")
X = np.diag([0.7, 1.3, 2.5])
Y = np.array([
    [0.25 + 0.05j, 0.40 - 0.15j, -0.10 + 0.20j],
    [0.40 + 0.15j, -0.35 + 0.00j, 0.30 - 0.10j],
    [-0.10 - 0.20j, 0.30 + 0.10j, 0.45 + 0.00j]
])
for a in [0.3, 0.5, 1.5, 2.0, -0.5]:
    D = np.zeros_like(Y, dtype=complex)
    for i in range(3):
        for j in range(3):
            lam_i, lam_j = X[i, i], X[j, j]
            K = (lam_j**a - lam_i**a) / (lam_j - lam_i) if i != j else a * lam_i**(a - 1)
            D[i, j] = K * Y[i, j]
    eps = 1e-6
    fd = (fractional_matrix_power(X + eps * Y, a) - fractional_matrix_power(X - eps * Y, a)) / (2 * eps)
    err = np.linalg.norm(D - fd) / max(1.0, np.linalg.norm(D))
    check(err < 1e-5, f"alpha={a}: finite-difference vs Loewner formula relative error {err:.2e}")

print("=== Check 4: positive integral representation for 0 < alpha < 1 ===")
lams = [0.8, 1.4, 2.2]
Y3 = np.array([
    [0.30, 0.20 - 0.10j, -0.15j],
    [0.20 + 0.10j, -0.25, 0.10 + 0.05j],
    [0.15j, 0.10 - 0.05j, 0.40]
])
for a in [0.25, 0.5, 0.75]:
    coeff = math.sin(math.pi * a) / math.pi
    D = np.zeros_like(Y3, dtype=complex)
    all_quad_ok = True
    for i in range(3):
        for j in range(3):
            li, lj = lams[i], lams[j]
            val, _ = quad(lambda ss: ss**a / ((li + ss) * (lj + ss)), 0.0, np.inf, limit=200)
            D[i, j] = coeff * val * Y3[i, j]
            # exact integral via Beta/hypergeometric not needed; compare convergent quadrature to itself with split
        # Compare to direct central finite difference of matrix power
    eps = 1e-6
    Xd = np.diag(lams)
    fd = (fractional_matrix_power(Xd + eps * Y3, a) - fractional_matrix_power(Xd - eps * Y3, a)) / (2 * eps)
    err = np.linalg.norm(D - fd) / max(1.0, np.linalg.norm(D))
    check(err < 1e-5, f"alpha={a}: positive integral representation error {err:.2e}")

print("=== Check 5: non-power log identity and finite difference ===")
X2 = np.diag([0.8, 1.5, 2.2])
Dlog = np.zeros_like(Y3, dtype=complex)
for i in range(3):
    for j in range(3):
        li, lj = [0.8, 1.5, 2.2][i], [0.8, 1.5, 2.2][j]
        val, _ = quad(lambda ss: 1.0 / ((li + ss) * (lj + ss)), 0.0, np.inf, limit=200)
        Dlog[i, j] = val * Y3[i, j]
eps = 1e-6
fdlog = (logm(X2 + eps * Y3) - logm(X2 - eps * Y3)) / (2 * eps)
errlog = np.linalg.norm(Dlog - fdlog) / max(1.0, np.linalg.norm(Dlog))
check(errlog < 1e-5, f"log derivative integral vs finite difference error {errlog:.2e}")

print("=== Check 6: Loewner matrices for operator-monotone and non-monotone functions ===")
pts = [0.5, 1.0, 2.0, 4.0]
def loewner_matrix(vals, f, fp):
    n = len(vals)
    M = np.zeros((n, n), dtype=float)
    for i in range(n):
        for j in range(n):
            M[i, j] = loewner(vals[i], vals[j], f, fp)
    return M

funcs_mono = [
    ("sqrt", math.sqrt, lambda x: 0.5 / math.sqrt(x)),
    ("log", math.log, lambda x: 1.0 / x),
    ("t/(1+t)", lambda x: x / (1.0 + x), lambda x: 1.0 / (1.0 + x)**2),
]
for name, f, fp in funcs_mono:
    M = loewner_matrix(pts, f, fp)
    eigs = np.linalg.eigvalsh(M)
    check(eigs.min() > -1e-12, f"{name}: Loewner matrix PSD (min eig={eigs.min():.2e})")

funcs_nonmono = [
    ("t^2", lambda x: x**2, lambda x: 2.0 * x),
    ("t^1.5", lambda x: x**1.5, lambda x: 1.5 * x**0.5),
]
for name, f, fp in funcs_nonmono:
    M = loewner_matrix(pts, f, fp)
    eigs = np.linalg.eigvalsh(M)
    check(eigs.min() < -1e-8, f"{name}: Loewner matrix not PSD (min eig={eigs.min():.2e})")

# Negative order: D_p(X)[I] = p X^{p-1} < 0 for p<0
p = -0.5
diagvals = [p * x**(p - 1) for x in [0.8, 1.4, 2.2]]
check(all(v < 0 for v in diagvals), "negative order p=-0.5: D_p(X)[I] negative on diagonal")

print("=== Check 7: 4x4 block embedding and two-dimensional spectral compression ===")
a = 1.5
X4 = np.diag([1.0, 4.0, 2.0, 2.0])
v4 = np.array([1.0, 1.0, 0.0, 0.0], dtype=complex)
Y4 = np.outer(v4, v4.conj())
D4 = np.zeros((4, 4), dtype=complex)
for i in range(4):
    for j in range(4):
        si, sj = X4[i, i], X4[j, j]
        K = (sj**a - si**a) / (sj - si) if abs(si - sj) > 1e-14 else a * si**(a - 1)
        D4[i, j] = K * Y4[i, j]
comp = D4[:2, :2]
l1, l2 = 1.0, 4.0
L2 = np.array([
    [a * l1**(a - 1), (l2**a - l1**a) / (l2 - l1)],
    [(l2**a - l1**a) / (l2 - l1), a * l2**(a - 1)]
])
check(np.linalg.norm(comp - L2) < 1e-12, "4x4 compression equals 2x2 Loewner matrix")
check(np.linalg.det(comp) < -1e-12, f"2x2 compressed determinant negative ({np.linalg.det(comp):.4f})")
check(np.linalg.eigvalsh(D4).min() < -1e-8, "full 4x4 D_alpha(X)[Y] has a negative eigenvalue")

# Scalar block: X=cI gives D=alpha c^(alpha-1) Y positive for positive Y
c = 2.0
Dscalar = a * c**(a - 1) * Y4
check(np.linalg.eigvalsh(Dscalar).min() > -1e-12, "scalar X=cI yields positive semidefinite derivative")

print("=== Check 8: finite-t resolvent identity (5.9) for fractional powers ===")
Xd = np.diag([0.7, 1.3, 2.3])
Yd = np.diag([0.20, -0.10, 0.30])
t0 = 0.05
Xt = Xd + t0 * Yd
for a in [0.35, 0.5, 0.8]:
    coeff = math.sin(math.pi * a) / math.pi
    rhs = np.zeros((3, 3), dtype=float)
    for i in range(3):
        li = Xd[i, i]
        mi = Xt[i, i]
        val, _ = quad(lambda ss: ss**a / ((li + ss) * (mi + ss)), 0.0, np.inf, limit=200)
        rhs[i, i] = t0 * coeff * val * Yd[i, i]
    lhs = fractional_matrix_power(Xt, a) - fractional_matrix_power(Xd, a)
    err = np.linalg.norm(lhs - rhs) / max(1.0, np.linalg.norm(lhs))
    check(err < 1e-6, f"alpha={a}: finite-t identity error {err:.2e}")

print("")
if failed == 0:
    print(f"ALL CHECKS PASSED ({passed} checks)")
else:
    print(f"FAILED: {failed} failures out of {passed + failed} checks")
    raise SystemExit(1)
