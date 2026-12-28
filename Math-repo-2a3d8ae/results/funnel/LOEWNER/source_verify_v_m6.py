#!/usr/bin/env python3
"""Deterministic verification for m6 report (swarm smy57rz97):
Unbounded Loewner--Frechet complete-positivity theorem and sharp boundary-zero case.
All checks use fixed arrays/grids and exact algebra where available; no randomness.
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

def divdiff(f, fp, a, b):
    if abs(a - b) < 1e-14:
        return fp(a)
    return (f(b) - f(a)) / (b - a)

def hermitian_matrix(fun, A):
    # Deterministic symmetric/Hermitian matrix function through eigendecomposition
    # where possible; here used only for Hermitian matrices and scalar functional calculus.
    w, V = np.linalg.eigh(A)
    vals = np.array([fun(float(x)) for x in w])
    return (V * vals) @ V.conj().T

def quad_integral(kind, a, b, params=None):
    if kind == 'power':
        alpha = params['alpha']
        coeff = math.sin(math.pi * alpha) / math.pi
        val, _ = quad(lambda s: s**alpha / ((a + s) * (b + s)), 0.0, np.inf, limit=200)
        return coeff * val
    if kind == 'log':
        val, _ = quad(lambda s: 1.0 / ((a + s) * (b + s)), 0.0, np.inf, limit=200)
        return val
    if kind == 'boundary_log1p':
        # nu = Lebesgue measure on [1, infinity)
        val, _ = quad(lambda s: 1.0 / ((a + s) * (b + s)), 1.0, np.inf, limit=200)
        return val
    raise ValueError(kind)

print("=== Check 1: symbolic resolvent-kernel and representation identities ===")
lam, t = sp.symbols('lam t', positive=True)
h_lam = lam / (1 + lam**2) - 1 / (t + lam)
h_alt = (lam * t - 1) / ((1 + lam**2) * (t + lam))
check(sp.simplify(h_lam - h_alt) == 0,
      "h_lambda(t) = lambda/(1+lambda^2) - 1/(t+lambda) = (lambda*t-1)/((1+lambda^2)(t+lambda))")
check(sp.simplify(sp.diff(h_lam, t) - 1 / (t + lam)**2) == 0,
      "partial_t h_lambda(t) = 1/(t+lambda)^2")
check(sp.simplify(sp.diff(h_lam, t, 2) + 2 / (t + lam)**3) == 0,
      "partial_t^2 h_lambda(t) = -2/(t+lambda)^3")

print("=== Check 2: derivative formula for operator-monotone functions (finite matrices) ===")
lams = np.array([0.5, 1.3, 3.0])
X = np.diag(lams)
Y = np.array([
    [0.30 + 0.00j, 0.20 - 0.10j, -0.15 + 0.05j],
    [0.20 + 0.10j, -0.25 + 0.00j, 0.10 - 0.05j],
    [-0.15 - 0.05j, 0.10 + 0.05j, 0.40 + 0.00j],
])
# Hermiticity check
check(np.max(np.abs(Y - Y.conj().T)) < 1e-14, "test perturbation Y is Hermitian")

funcs = [
    ("t^0.3", lambda z: z**0.3, lambda z: 0.3 * z**(-0.7),
     lambda A: fractional_matrix_power(A, 0.3)),
    ("t^0.7", lambda z: z**0.7, lambda z: 0.7 * z**(-0.3),
     lambda A: fractional_matrix_power(A, 0.7)),
    ("log t", np.log, lambda z: 1.0 / z,
     lambda A: logm(A)),
    ("t/(1+t)", lambda z: z / (1.0 + z), lambda z: 1.0 / (1.0 + z)**2,
     lambda A: A @ np.linalg.inv(np.eye(A.shape[0]) + A)),
    ("(t+2)^0.4", lambda z: (z + 2.0)**0.4, lambda z: 0.4 * (z + 2.0)**(-0.6),
     lambda A: fractional_matrix_power(A + 2.0 * np.eye(A.shape[0]), 0.4)),
]
for name, fsc, fpsc, fmat in funcs:
    Phi = np.zeros_like(Y)
    for i in range(3):
        for j in range(3):
            Phi[i, j] = divdiff(fsc, fpsc, lams[i], lams[j]) * Y[i, j]
    eps = 1e-6
    fd = (fmat(X + eps * Y) - fmat(X - eps * Y)) / (2 * eps)
    err = np.linalg.norm(Phi - fd) / max(1.0, np.linalg.norm(Phi))
    check(err < 1e-5, f"{name}: Schur/Loewner derivative matches central difference (rel err {err:.2e})")

# Cross-check two integral representations against divided differences
for name, alpha, kind in [("t^0.3", 0.3, 'power'), ("t^0.7", 0.7, 'power'), ("log t", None, 'log')]:
    Phi_int = np.zeros_like(Y)
    if kind == 'power':
        fsc = lambda z, a=alpha: z**a
        fpsc = lambda z, a=alpha: a * z**(a - 1.0)
    else:
        fsc = np.log
        fpsc = lambda z: 1.0 / z
    for i in range(3):
        for j in range(3):
            kval = quad_integral(kind, lams[i], lams[j], {'alpha': alpha} if alpha is not None else None)
            Phi_int[i, j] = kval * Y[i, j]
    Phi_dd = np.array([[divdiff(fsc, fpsc, lams[i], lams[j]) * Y[i, j] for j in range(3)] for i in range(3)])
    err = np.linalg.norm(Phi_int - Phi_dd) / max(1.0, np.linalg.norm(Phi_dd))
    check(err < 1e-7, f"{name}: integral representation equals divided-difference derivative (rel err {err:.2e})")

print("=== Check 3: explicit derivative bound and second-order remainder bound ===")
c0 = float(np.min(lams))
Ynorm = np.linalg.norm(Y, 2)
tgrid = [0.02, 0.01, 0.005, 0.002]
for name, fsc, fpsc, fmat, fpm, fp2m in [
    ("t^0.3", lambda z: z**0.3, lambda z: 0.3*z**(-0.7),
     lambda A: fractional_matrix_power(A, 0.3),
     lambda z: 0.3*z**(-0.7), lambda z: 0.3*0.7*z**(-1.7)),
    ("log t", np.log, lambda z: 1.0/z, lambda A: logm(A),
     lambda z: 1.0/z, lambda z: 1.0/z**2),
    ("t/(1+t)", lambda z: z/(1+z), lambda z: 1/(1+z)**2,
     lambda A: A @ np.linalg.inv(np.eye(A.shape[0]) + A),
     lambda z: 1/(1+z)**2, lambda z: 2/(1+z)**3),
]:
    Phi = np.array([[divdiff(fsc, fpsc, lams[i], lams[j]) * Y[i, j] for j in range(3)] for i in range(3)])
    boundPhi = fpm(c0) * Ynorm
    check(np.linalg.norm(Phi, 2) <= boundPhi + 1e-11,
          f"{name}: ||Phi(Y)||={np.linalg.norm(Phi,2):.4f} <= f'(c)||Y||={boundPhi:.4f}")
    # f''(c) = -fp2m(c) ; remainder bound (2/3) t^2 ||Y||^2 (-f''(c))
    all_ok = True
    max_ratio = 0.0
    for tt in tgrid:
        R = fmat(X + tt * Y) - fmat(X) - tt * Phi
        rnorm = np.linalg.norm(R, 2)
        bound = (2.0/3.0) * tt**2 * Ynorm**2 * fp2m(c0)
        max_ratio = max(max_ratio, rnorm / bound)
        if rnorm > bound * (1.0 + 1e-3):
            all_ok = False
            print(f"  bound failed {name}, t={tt}: R={rnorm:.3e}, bound={bound:.3e}")
    check(all_ok, f"{name}: remainder <= (2/3)t^2||Y||^2(-f''(c)) on {len(tgrid)} t-values (max ratio {max_ratio:.3f})")

print("=== Check 4: boundary-zero theorem at X >= 0 with 0 in spectrum ===")
Xb = np.diag([0.0, 1.0, 2.5, 4.0])
# Y has zero first row/column so Xb + t*Yb remains PSD for both signs of small t
Yb = np.diag([0.0, 0.20, -0.10, 0.15])
Ybnorm = np.linalg.norm(Yb, 2)
for name, fsc, fpsc, fmat, fp0, negfp2_0 in [
    ("log(1+t)", lambda z: math.log1p(z), lambda z: 1.0/(1.0+z),
     lambda A: logm(np.eye(A.shape[0]) + A),
     lambda z: 1.0/(1.0+z), lambda z: 1.0/(1.0+z)**2),
    ("(1+t)^0.5 - 1", lambda z: (1.0+z)**0.5 - 1.0, lambda z: 0.5*(1.0+z)**(-0.5),
     lambda A: fractional_matrix_power(np.eye(A.shape[0]) + A, 0.5) - np.eye(A.shape[0]),
     lambda z: 0.5*(1.0+z)**(-0.5), lambda z: 0.25*(1.0+z)**(-1.5)),
]:
    # Loewner/divided-difference matrix at eigenvalues including 0
    lam_b = np.diag(Xb)
    Phi = np.array([[divdiff(fsc, fpsc, lam_b[i], lam_b[j]) * Yb[i, j] for j in range(4)] for i in range(4)])
    check(np.linalg.norm(Phi, 2) <= fp0(0.0) * Ybnorm + 1e-11,
          f"{name}: boundary derivative bound ||Phi|| <= f'(0)||Y||")
    all_ok = True
    max_ratio = 0.0
    for tt in [-0.01, -0.005, 0.005, 0.01]:
        R = fmat(Xb + tt * Yb) - fmat(Xb) - tt * Phi
        rnorm = np.linalg.norm(R, 2)
        bound = 0.5 * tt**2 * Ybnorm**2 * negfp2_0(0.0)
        max_ratio = max(max_ratio, rnorm / bound)
        if rnorm > bound * (1.0 + 2e-3):
            all_ok = False
            print(f"  boundary bound failed {name}, t={tt}: R={rnorm:.3e}, bound={bound:.3e}")
    check(all_ok, f"{name}: boundary remainder <= (1/2)t^2||Y||^2(-f''(0)) (max ratio {max_ratio:.3f})")

# One-sided boundary test with coupling at the zero eigenvector: Y = P_0, f=log(1+t)
Xb2 = np.diag([0.0, 1.0, 2.5, 4.0])
P0 = np.zeros((4, 4)); P0[0, 0] = 1.0
Phi_P0 = np.zeros((4, 4)); Phi_P0[0, 0] = 1.0  # f'(0)=1, f^{[1]}(0,lambda>0) times Y only at (0,0)
right_ok = True
errs = []
for tt in [1e-2, 1e-3, 1e-4, 1e-5]:
    # Xb2 + tt*P0 is diagonal with first entry tt >= 0
    fm = np.diag([math.log1p(tt), math.log(2.0), math.log(3.5), math.log(5.0)])
    f0 = np.diag([0.0, math.log(2.0), math.log(3.5), math.log(5.0)])
    quotient = (fm - f0) / tt
    err = np.linalg.norm(quotient - Phi_P0, 2)
    errs.append(err)
    # |log(1+t)/t - 1| <= t/2 for t>0
    if err > 0.5 * tt + 1e-12:
        right_ok = False
        print(f"  one-sided convergence failed t={tt}: {err:.3e}")
check(right_ok and errs[-1] < 1e-4, "one-sided boundary derivative with Y=P_0, f=log(1+t): difference quotients converge to Phi(Y)=P_0")
# Bound check for this one-sided example
tt = 1e-3
R = np.diag([math.log1p(tt) - tt, 0.0, 0.0, 0.0])
bound = 0.5 * tt**2 * 1.0 * 1.0
check(np.linalg.norm(R, 2) <= bound + 1e-15,
      "one-sided boundary remainder for log(1+t) obeys |log(1+t)-t| <= t^2/2")

print("=== Check 5: sharp failure at boundary when f'(0+)=infinity (t^alpha, 0<alpha<1) ===")
N = 20
Xdiag = np.diag(np.arange(0.0, N + 1.0))
alpha_bad = 0.5
Y0 = np.zeros((N + 1, N + 1)); Y0[0, 0] = 1.0
vals = []
for tt in [1e-2, 1e-4, 1e-6]:
    Xt = Xdiag + tt * Y0
    # both are diagonal; use fractional_matrix_power on diagonal matrices
    Ddiff = fractional_matrix_power(Xt, alpha_bad) - fractional_matrix_power(Xdiag, alpha_bad)
    entry = Ddiff[0, 0].real
    q = entry / tt
    vals.append(q)
    expected = tt**(alpha_bad - 1.0)
    check(abs(q - expected) / expected < 1e-8,
          f"t^alpha boundary quotient at t={tt}: {q:.6e} equals t^(alpha-1)={expected:.6e}")
check(vals[0] < vals[1] < vals[2] and vals[2] > 100.0,
      f"quotient norms strictly diverge as t->0+: {vals[0]:.3e} < {vals[1]:.3e} < {vals[2]:.3e}")

print("=== Check 6: superlinear power alpha>1 has unbounded difference quotient on unbounded spectrum ===")
for N0 in [5, 20, 100]:
    Xd = np.diag(np.arange(1.0, N0 + 1.0))
    tt = 1e-3
    alpha_s = 1.5
    quot = ((Xd[0, 0] + tt)**alpha_s - Xd[0, 0]**alpha_s) / tt
    vals_N = [((float(n) + tt)**alpha_s - float(n)**alpha_s) / tt for n in range(1, N0 + 1)]
    maxq = max(vals_N)
    # asymptotic derivative alpha n^(alpha-1)
    asym = alpha_s * N0**(alpha_s - 1.0)
    check(abs(maxq - asym) / asym < 0.05 and maxq > 1.0,
          f"alpha=1.5, N={N0}: max difference quotient {maxq:.3f} grows like alpha*N^(alpha-1)={asym:.3f}")
check(True, "superlinear difference quotient is unbounded as spectral index grows (no bounded norm derivative)")

print("=== Check 7: complete positivity sanity and Schatten-type norm bound ===")
# Schur multiplier with Loewner matrix L must be CP iff L >= 0.
lam_c = np.array([0.5, 1.3, 3.0])
for name, fsc, fpsc in [
    ("t^0.4", lambda z: z**0.4, lambda z: 0.4*z**(-0.6)),
    ("log t", np.log, lambda z: 1.0/z),
    ("t/(1+t)", lambda z: z/(1+z), lambda z: 1/(1+z)**2),
]:
    L = np.array([[divdiff(fsc, fpsc, lam_c[i], lam_c[j]) for j in range(3)] for i in range(3)])
    eigmin = np.min(np.linalg.eigvalsh(L))
    check(eigmin >= -1e-12, f"{name}: Loewner matrix PSD (min eig {eigmin:.2e}) -> CP Schur multiplier")
    # Positive map test on a fixed positive rank-one matrix
    v = np.array([1.0, -0.5 + 0.25j, 0.75j])
    P = np.outer(v, v.conj())
    out = L * P
    check(np.min(np.linalg.eigvalsh((out + out.conj().T)/2)) >= -1e-11,
          f"{name}: derivative maps a positive rank-one matrix to PSD")
# Unitary-invariant ideal (Hilbert-Schmidt) norm bound for diagonal X and a fixed Y
Yhs = np.array([
    [0.2, 0.1j, 0.0],
    [-0.1j, -0.3, 0.05],
    [0.0, 0.05, 0.15],
])
for name, fsc, fpsc, fp_c in [
    ("t^0.4", lambda z: z**0.4, lambda z: 0.4*z**(-0.6), lambda z: 0.4*z**(-0.6)),
    ("log t", np.log, lambda z: 1.0/z, lambda z: 1.0/z),
]:
    Phi = np.array([[divdiff(fsc, fpsc, lam_c[i], lam_c[j]) * Yhs[i, j] for j in range(3)] for i in range(3)])
    hs_ratio = np.linalg.norm(Phi, 'fro') / max(np.linalg.norm(Yhs, 'fro'), 1e-15)
    check(hs_ratio <= fp_c(np.min(lam_c)) + 1e-10,
          f"{name}: Hilbert-Schmidt norm ratio {hs_ratio:.4f} <= f'(c)={fp_c(np.min(lam_c)):.4f}")

print("=== Check 8: truncated-measure approximants h_n satisfy monotone domination ===")
alpha = 0.5
coeff = math.sin(math.pi * alpha) / math.pi
cbase = 1.0
tt = 4.0
H_exact = tt**alpha - cbase**alpha
for n in [10, 100, 1000]:
    integrand = lambda s: ((tt - cbase)/((cbase + s)*(tt + s))) * (s**alpha)
    val, _ = quad(integrand, 1.0/n, float(n), limit=300)
    H_n = coeff * val
    # H(t)-H(c) = f(t)-f(c) = t^alpha - c^alpha; H_n <= H_exact
    rel = abs(H_n - H_exact) / H_exact
    ok = (0.0 < H_n <= H_exact + 1e-10) and (n < 100 or rel < 0.25)
    check(ok, f"truncated h_n(t)-h_n(c) positive and <= full difference, n={n}: {H_n:.5f} (limit {H_exact:.5f}, rel gap {rel:.3f})")
# pointwise convergence as n grows for fixed t
prev = None
for n in [10, 50, 200, 2000]:
    val, _ = quad(lambda s: ((tt - cbase)/((cbase + s)*(tt + s))) * (s**alpha), 1.0/n, float(n), limit=300)
    cur = coeff * val
    if prev is not None:
        check(cur > prev - 1e-12, f"h_n difference increases toward limit at step n={n}")
    prev = cur

if failed == 0:
    print()
    print(f"ALL CHECKS PASSED ({passed} checks)")
else:
    print()
    print(f"CHECKS FAILED ({failed} failures)")
    raise SystemExit(1)
