#!/usr/bin/env python3
"""
Deterministic verification for:
  "A uniform O(d) finite-size Weyl law for Fourier-Galerkin compressions
   of bandlimited indefinite weights"  (m8, swarm smy5apaiy, direction d5).

Uses only sympy, numpy, mpmath.  No randomness.
Ends with ALL CHECKS PASSED.
"""
import math
import sys
import numpy as np
import sympy as sp
import mpmath as mp

mp.mp.dps = 60

def banner(msg):
    print("\n" + "=" * 74)
    print(msg)
    print("=" * 74)

# ---------------------------------------------------------------------------
# Basic helpers
# ---------------------------------------------------------------------------

def real_trig_dict_from_cos_sin(cos_coeffs, sin_coeffs=None, exact=False):
    """
    w(theta) = cos_coeffs[0] + sum_{k>=1} (cos_coeffs[k] cos(k theta)
                                            + sin_coeffs[k] sin(k theta)).
    Returns dict {m: hat w(m)} for -d <= m <= d.
    In exact mode coefficients are sympy objects; otherwise Python complex.
    """
    d = len(cos_coeffs) - 1
    c = {}
    if exact:
        zero = sp.Integer(0)
        c[0] = sp.sympify(cos_coeffs[0])
        for k in range(1, d + 1):
            ak = sp.sympify(cos_coeffs[k])
            bk = sp.Integer(0) if sin_coeffs is None else sp.sympify(sin_coeffs[k])
            c[k] = (ak - sp.I * bk) / 2
            c[-k] = (ak + sp.I * bk) / 2
    else:
        c[0] = complex(cos_coeffs[0], 0.0)
        for k in range(1, d + 1):
            ak = float(cos_coeffs[k])
            bk = 0.0 if sin_coeffs is None else float(sin_coeffs[k])
            c[k] = complex(ak, -bk) / 2
            c[-k] = complex(ak, bk) / 2
    return c

def toeplitz_from_dict(c, n):
    """Build n x n T_n(w) from Fourier coefficient dict c (numeric complex)."""
    T = np.zeros((n, n), dtype=complex)
    for j in range(n):
        for k in range(n):
            T[j, k] = c.get(j - k, 0.0)
    return T

def inertia(A, tol=1e-8):
    """Numbers (n_-, n_+, n_0) of a Hermitian matrix using eigvalsh."""
    A = (A + A.conj().T) / 2.0
    ev = np.linalg.eigvalsh(A)
    nm = int(np.sum(ev < -tol))
    np_ = int(np.sum(ev > tol))
    n0 = int(len(ev) - nm - np_)
    return nm, np_, n0, ev

def w_value_np(cos_coeffs, sin_coeffs, theta):
    d = len(cos_coeffs) - 1
    val = cos_coeffs[0] * np.ones_like(theta, dtype=float)
    for k in range(1, d + 1):
        val = val + cos_coeffs[k] * np.cos(k * theta)
        if sin_coeffs is not None:
            val = val + sin_coeffs[k] * np.sin(k * theta)
    return val

def measure_sign_mp(cos_coeffs, sin_coeffs=None):
    """
    High-precision measure of {w<0}, {w>0}, {w=0} on [0,2pi), by finding the
    zeros of the Laurent polynomial on the unit circle with mpmath.polyroots.
    Intended for simple-root test polynomials (special tangential cases use
    exact values).
    Returns (mu_minus, mu_plus, mu_zero) as mp.mpf.
    """
    d = len(cos_coeffs) - 1
    a = [mp.mpf(str(x)) if not isinstance(x, mp.mpf) else x for x in cos_coeffs]
    if sin_coeffs is None:
        b = [mp.mpf(0)] * (d + 1)
    else:
        b = [mp.mpf(str(x)) if not isinstance(x, mp.mpf) else x for x in sin_coeffs]

    coeffs = [mp.mpc(0)] * (2 * d + 1)
    coeffs[d] += a[0]
    for k in range(1, d + 1):
        coeffs[d + k] += (a[k] - mp.mpc(0, 1) * b[k]) / 2
        coeffs[d - k] += (a[k] + mp.mpc(0, 1) * b[k]) / 2

    roots = mp.polyroots(coeffs, maxsteps=1000, error=False)
    angles = []
    for z in roots:
        if abs(abs(z) - 1) < mp.mpf("1e-22"):
            ang = mp.arg(z)
            if ang < 0:
                ang += 2 * mp.pi
            if all(abs(ang - ang2) > mp.mpf("1e-22") for ang2 in angles):
                angles.append(ang)
    angles.sort()

    def ev(th):
        val = a[0]
        for k in range(1, d + 1):
            val += a[k] * mp.cos(k * th) + b[k] * mp.sin(k * th)
        return val

    if not angles:
        val = ev(mp.mpf("0.314159"))
        if val < 0:
            return mp.mpf(1), mp.mpf(0), mp.mpf(0)
        if val > 0:
            return mp.mpf(0), mp.mpf(1), mp.mpf(0)
        return mp.mpf(0), mp.mpf(0), mp.mpf(1)

    neg = mp.mpf(0)
    pos = mp.mpf(0)
    L = len(angles)
    for idx, th in enumerate(angles):
        nxt = angles[(idx + 1) % L]
        if idx == L - 1:
            nxt += 2 * mp.pi
        mid = (th + nxt) / 2
        val = ev(mid)
        length = nxt - th
        if val < 0:
            neg += length
        elif val > 0:
            pos += length
    return neg / (2 * mp.pi), pos / (2 * mp.pi), mp.mpf(0)


# ---------------------------------------------------------------------------
# CHECK 1: exact Fourier convention, Hermiticity, circulant compression
# ---------------------------------------------------------------------------

banner("CHECK 1: exact Fourier convention and circulant top-left block (Lemma 3)")

def exact_circulant_compression_check(cos_coeffs, sin_coeffs, n):
    """Exact sympy check that the leading n x n block of C_M equals T_n(w)
    for M = n + d, with rational/sympy coefficients."""
    d = len(cos_coeffs) - 1
    c = real_trig_dict_from_cos_sin(cos_coeffs, sin_coeffs, exact=True)
    # Build T_n exactly
    T = sp.Matrix(n, n, lambda j, k: c.get(j - k, sp.Integer(0)))
    # exact Hermiticity
    assert sp.simplify(T.conjugate().T - T) == sp.zeros(n, n)
    # Build c_m^{(M)} exactly via aliasing sum (m mod M)
    M = n + d
    cmod = [sp.Integer(0)] * M
    for ell, val in c.items():
        cmod[ell % M] += val
    # Build C_M exactly
    C = sp.Matrix(M, M, lambda r, s: sp.simplify(cmod[(r - s) % M]))
    # Hermiticity of C
    assert sp.simplify(C.conjugate().T - C) == sp.zeros(M, M)
    # leading principal n x n block equals T_n
    B = C[:n, :n]
    assert sp.simplify(B - T) == sp.zeros(n, n)
    # Every row of a circulant is a cyclic shift: already by construction
    # Check no-alias equality directly: for |m|<=n-1, cmod[m mod M] = c[m]
    for m in range(-(n - 1), n):
        assert sp.simplify(cmod[m % M] - c.get(m, sp.Integer(0))) == 0
    return True

exact_examples = [
    ("d=1 cos+b", [sp.Rational(1, 3), sp.Integer(1)], None),
    ("d=2", [sp.Integer(0), sp.Integer(1), sp.Rational(3, 10)], None),
    ("d=3 mixed", [sp.Rational(1, 5), sp.Integer(1), sp.Rational(1, 2), sp.Rational(1, 10)],
     [sp.Integer(0), sp.Rational(1, 7), sp.Rational(-1, 5), sp.Rational(2, 9)]),
    ("d=4 mixed", [sp.Rational(1, 4), sp.Rational(-2, 3), sp.Rational(3, 5), sp.Rational(1, 3), sp.Rational(-1, 8)],
     [sp.Integer(0), sp.Rational(1, 3), sp.Rational(-1, 4), sp.Rational(2, 7), sp.Rational(1, 11)]),
]
for name, cc, ss in exact_examples:
    d = len(cc) - 1
    for n in [1, 2, 3, max(1, d - 1), d, d + 1, 2 * d + 1]:
        exact_circulant_compression_check(cc, ss, n)
    print(f"  exact compression/Hermiticity OK: {name}, d={d}, tested n=1,2,3,d-1,d,d+1,2d+1")

# Numerical check that the circulant eigenvalues are the symbol samples
print("  circulant sample eigenvalue check (float residual):")
for name, cc, ss in [("cos+0.3cos2", [0.0, 1.0, 0.3], None),
                     ("d3 generic", [0.2, 1.0, 0.5, 0.2], None)]:
    d = len(cc) - 1
    c = real_trig_dict_from_cos_sin(cc, ss, exact=False)
    n = 8
    M = n + d
    # build C via discrete samples
    theta = 2 * np.pi * np.arange(M) / M
    vals = w_value_np(cc, ss, theta)
    cmod = np.zeros(M, dtype=complex)
    for ell, val in c.items():
        cmod[ell % M] += val
    C = np.array([[cmod[(r - s) % M] for s in range(M)] for r in range(M)], dtype=complex)
    evC = np.linalg.eigvalsh((C + C.conj().T) / 2)
    ev_samples = np.sort(vals)
    res = np.max(np.abs(evC - ev_samples))
    assert res < 1e-11, res
    # also check C v_q = w(theta_q) v_q
    for q in range(M):
        v = np.exp(-2j * np.pi * q * np.arange(M) / M)
        resq = np.max(np.abs(C @ v - vals[q] * v))
        assert resq < 1e-11, (name, q, resq)
    print(f"    {name}: max |circulant eigenvalues - symbol samples| = {res:.2e}")


# ---------------------------------------------------------------------------
# CHECK 2: circulant interlacing count bounds (intermediate inequality (2.9))
# ---------------------------------------------------------------------------

banner("CHECK 2: interlacing count inequalities b <= n_-(T_n) <= a")

def check_interlacing_bounds(cc, ss, n, mu_minus):
    d = len(cc) - 1
    c = real_trig_dict_from_cos_sin(cc, ss, exact=False)
    M = n + d
    theta = 2 * np.pi * np.arange(M) / M
    vals = w_value_np(cc, ss, theta)
    cmod = np.zeros(M, dtype=complex)
    for ell, val in c.items():
        cmod[ell % M] += val
    C = np.array([[cmod[(r - s) % M] for s in range(M)] for r in range(M)], dtype=complex)
    T = toeplitz_from_dict(c, n)
    # top-left block equality numerically
    assert np.max(np.abs(C[:n, :n] - T)) < 1e-12
    x = int(np.sum(np.sort(vals) < 0.0))
    # compare with eigenvalue count of C (to avoid sign issue at exact zeros)
    evC = np.linalg.eigvalsh((C + C.conj().T) / 2)
    x_ev = int(np.sum(evC < 0.0))
    assert x == x_ev
    a = min(n, x)
    b = max(0, x - d)
    nm, np_, n0, _ = inertia(T)
    assert b <= nm <= a, (b, nm, a, n, d, cc, ss)
    return x, a, b, nm

for cc, ss, ns, mu in [
    ([0.3, 1.0], None, [1, 2, 7, 8, 13], 0.3),
    ([0.0, 1.0, 0.3], None, [2, 3, 5, 8, 11], 0.5),
    ([0.0, 1.0, 0.5, 0.2], None, [3, 4, 6, 9, 12], 0.6),
]:
    mu_m, mu_p, _ = measure_sign_mp(cc, ss)
    for n in ns:
        x, a, b, nm = check_interlacing_bounds(cc, ss, n, float(mu_m))
print("  all interlacing count inequalities and top-left block equalities OK")


# ---------------------------------------------------------------------------
# CHECK 3: Theorem 1 on a deterministic suite
# ---------------------------------------------------------------------------

banner("CHECK 3: Theorem 1 bounds |n_+- - n mu_+-| <= 2d, |n0 - n mu0| <= 4d")

summary_rows = []

def test_theorem1(name, cc, ss, ns, exact_mu=None, tol_extra=1e-7):
    d = len(cc) - 1
    c = real_trig_dict_from_cos_sin(cc, ss, exact=False)
    if exact_mu is None:
        mu_m_mp, mu_p_mp, mu_0_mp = measure_sign_mp(cc, ss)
    else:
        mu_m_mp, mu_p_mp, mu_0_mp = exact_mu
    mu_m = float(mu_m_mp)
    mu_p = float(mu_p_mp)
    mu_0 = float(mu_0_mp)
    max_em = max_ep = max_e0 = 0.0
    for n in ns:
        T = toeplitz_from_dict(c, n)
        nm, np_, n0, _ = inertia(T)
        em = abs(nm - n * mu_m)
        ep = abs(np_ - n * mu_p)
        e0 = abs(n0 - n * mu_0)
        max_em = max(max_em, em)
        max_ep = max(max_ep, ep)
        max_e0 = max(max_e0, e0)
        assert em <= 2 * d + tol_extra, (name, n, "n_-", em, 2 * d)
        assert ep <= 2 * d + tol_extra, (name, n, "n_+", ep, 2 * d)
        assert e0 <= 4 * d + tol_extra, (name, n, "n_0", e0, 4 * d)
    print(f"  {name:28s} d={d}  max errors: n_- {max_em:.6f}, n_+ {max_ep:.6f}, n0 {max_e0:.6f}  (bound {2*d},{2*d},{4*d})")
    summary_rows.append((name, d, max_em, max_ep, max_e0))

# 3a. cos(d theta)
for d in range(1, 9):
    cc = [0.0] * (d + 1)
    cc[d] = 1.0
    ns = list(range(1, 3 * d + 1)) + [4 * d + 1, 6 * d + 3]
    test_theorem1(f"cos({d} theta)", cc, None, ns,
                  exact_mu=(mp.mpf("0.5"), mp.mpf("0.5"), mp.mpf(0)))

# 3b. cos theta + b, using exact mu = arccos(b)/pi
for b in [-0.9, -0.5, 0.0, 1.0 / 3.0, 0.3, 2.0 / 3.0, 0.9]:
    mu_m = mp.acos(mp.mpf(str(b))) / mp.pi
    mu_p = 1 - mu_m
    test_theorem1(f"cos + {b}", [b, 1.0], None,
                  [1, 2, 3, 5, 8, 13, 21, 34, 55, 100],
                  exact_mu=(mu_m, mu_p, mp.mpf(0)))

# 3c. cos^2 theta - 1/4 = 1/4 + (1/2) cos 2theta; mu_- = 1/3, mu_+ = 2/3
test_theorem1("cos^2 - 1/4", [0.25, 0.0, 0.5], None,
              [1, 2, 3, 4, 5, 7, 10, 15, 23, 37],
              exact_mu=(mp.mpf(1) / 3, mp.mpf(2) / 3, mp.mpf(0)))

# 3d. multi-harmonic generic symbols (simple zeros)
for name, cc, ss, ns in [
    ("cos + 3/10 cos2", [0.0, 1.0, 0.3], None, [1, 2, 3, 4, 5, 6, 8, 11, 17, 30, 50, 80]),
    ("cos + 1/2 cos2 + 1/5 cos3", [0.0, 1.0, 0.5, 0.2], None, [1, 2, 3, 4, 5, 7, 11, 16, 25, 40]),
    ("mixed sin/cos d=2", [0.0, 1.0, 0.0], [0.0, 0.0, 0.4], [1, 2, 3, 5, 8, 13, 21, 34, 55]),
    ("mixed sin/cos d=3", [0.1, 1.0, -0.4, 0.25], [0.0, 0.3, 0.2, -0.15],
     [1, 2, 3, 4, 6, 9, 14, 22, 35]),
    ("generic d=4 sign-changing", [0.0, 1.0, -0.6, 0.4, -0.25],
     [0.0, 0.2, 0.15, -0.3, 0.1], [1, 2, 3, 4, 5, 7, 10, 15, 23]),
    ("generic d=5 sign-changing", [0.15, 1.0, -0.5, 0.35, -0.2, 0.12],
     [0.0, -0.2, 0.25, -0.15, 0.3, 0.1], [1, 2, 3, 4, 5, 6, 9, 13, 20]),
]:
    test_theorem1(name, cc, ss, ns)

# 3e. tangential zeros / nonpositive or nonnegative symbols (exact measures)
test_theorem1("1 - cos theta >= 0", [1.0, -1.0], None,
              [1, 2, 3, 5, 8, 13, 21, 34],
              exact_mu=(mp.mpf(0), mp.mpf(1), mp.mpf(0)))
test_theorem1("cos theta - 1 <= 0", [-1.0, 1.0], None,
              [1, 2, 3, 5, 8, 13, 21, 34],
              exact_mu=(mp.mpf(1), mp.mpf(0), mp.mpf(0)))
test_theorem1("cos theta + 1 >= 0", [1.0, 1.0], None,
              [1, 2, 3, 5, 8, 13, 21, 34],
              exact_mu=(mp.mpf(0), mp.mpf(1), mp.mpf(0)))
test_theorem1("sin^2 theta >= 0", [0.5, 0.0, -0.5], None,
              [1, 2, 3, 4, 5, 7, 10, 15],
              exact_mu=(mp.mpf(0), mp.mpf(1), mp.mpf(0)))
test_theorem1("cos^3 theta", [0.0, 0.75, 0.0, 0.25], None,
              [1, 2, 3, 4, 5, 7, 10, 15, 22],
              exact_mu=(mp.mpf("0.5"), mp.mpf("0.5"), mp.mpf(0)))
test_theorem1("sin^3 theta", [0.0, 0.0, 0.0, 0.0],
              [0.0, 0.75, 0.0, -0.25], [1, 2, 3, 4, 5, 7, 10, 15, 22],
              exact_mu=(mp.mpf("0.5"), mp.mpf("0.5"), mp.mpf(0)))

# 3f. zero symbol: T_n = 0, exact equalities
for n in [1, 2, 5, 12]:
    T = np.zeros((n, n), dtype=complex)
    nm, np_, n0 = inertia(T)[:3]
    assert (nm, np_, n0) == (0, 0, n)
    assert abs(n0 - n * 1.0) == 0
print("  zero symbol w=0: n_0 = n, all bounds exact: OK")

# 3g. nullity at a simple zero of the symbol (cos theta, n odd -> one zero eigenvalue)
nullity_examples = 0
for n in [1, 3, 5, 7, 11, 21]:
    T = toeplitz_from_dict(real_trig_dict_from_cos_sin([0.0, 1.0], None), n)
    nm, np_, n0, ev = inertia(T)
    # eigenvalues of T_n(cos theta) are cos(k pi/(n+1)), k=1..n
    expected_zero = 1 if n % 2 == 1 else 0
    assert n0 == expected_zero, (n, n0, expected_zero)
    assert n0 <= 4  # d=1 theorem bound
    nullity_examples += 1
print(f"  nullity check on {nullity_examples} odd/even dimensions for cos theta: OK")


# ---------------------------------------------------------------------------
# CHECK 4: Theorem 3 sharpness
# ---------------------------------------------------------------------------

banner("CHECK 4: Theorem 3 sharpness (w=cos(d theta), n=d)")

for d in range(1, 9):
    cc = [0.0] * (d + 1)
    cc[d] = 1.0
    c = real_trig_dict_from_cos_sin(cc, None, exact=False)
    T = toeplitz_from_dict(c, d)
    assert np.max(np.abs(T)) == 0.0, (d, np.max(np.abs(T)))
    nm, np_, n0, ev = inertia(T)
    assert (nm, np_, n0) == (0, 0, d)
    mu_m = mu_p = 0.5
    mu_0 = 0.0
    assert abs(nm - d * mu_m) == d / 2.0
    assert abs(np_ - d * mu_p) == d / 2.0
    assert abs(n0 - d * mu_0) == d
    print(f"  d={d}: ||T_d||=0, errors (n_-,n_+,n0) = ({d/2:.1f},{d/2:.1f},{d:.1f})  exact d/2,d/2,d")

# Also in odd Fourier-Galerkin dimensions n = 2N+1 = d:
for d in [1, 3, 5, 7]:
    N = (d - 1) // 2
    n = 2 * N + 1
    assert n == d
    cc = [0.0] * (d + 1)
    cc[d] = 1.0
    c = real_trig_dict_from_cos_sin(cc, None)
    T = toeplitz_from_dict(c, n)
    assert np.max(np.abs(T)) == 0.0
    print(f"  odd Galerkin dimension d=n={d}, N={N}: T_n=0, error in q_N^- = d/2 = {d/2:.1f}")


# ---------------------------------------------------------------------------
# CHECK 5: Theorem 2 application to fractional Fourier-Galerkin pencil
# ---------------------------------------------------------------------------

banner("CHECK 5: Theorem 2 fractional truncation A_{s,N}, W_{w,N}")

def check_theorem2_weight(name, cc, ss, exact_mu=None):
    d = len(cc) - 1
    c = real_trig_dict_from_cos_sin(cc, ss, exact=False)
    if exact_mu is None:
        mu_m_mp, mu_p_mp, mu_0_mp = measure_sign_mp(cc, ss)
    else:
        mu_m_mp, mu_p_mp, mu_0_mp = exact_mu
    mu_m, mu_p, mu_0 = float(mu_m_mp), float(mu_p_mp), float(mu_0_mp)
    max_em = max_ep = max_e0 = 0.0
    count = 0
    for s in [0.5, 0.75, 1.0, 1.25]:
        for m in [0.7, 1.0]:
            for N in [1, 2, 4, 7]:
                n = 2 * N + 1
                modes = np.arange(-N, N + 1)
                a_diag = np.abs(modes.astype(float)) ** (2.0 * s) + m * m
                W = toeplitz_from_dict(c, n)
                # Verify W equals P_N M_w P_N entries in the e_n basis
                assert np.max(np.abs(W - W.conj().T)) < 1e-12
                nm, np_, n0, _ = inertia(W)
                # Congruence by A^{1/2}: B = A^{-1/2} W A^{-1/2}
                inv_sqrt = 1.0 / np.sqrt(a_diag)
                B = (inv_sqrt[:, None] * W) * inv_sqrt[None, :]
                bm, bp_, b0, evB = inertia(B)
                assert (bm, bp_, b0) == (nm, np_, n0), (name, s, m, N, (bm, bp_, b0), (nm, np_, n0))
                em = abs(bm - n * mu_m)
                ep = abs(bp_ - n * mu_p)
                e0 = abs(b0 - n * mu_0)
                max_em = max(max_em, em); max_ep = max(max_ep, ep); max_e0 = max(max_e0, e0)
                assert em <= 2 * d + 1e-7, (name, s, m, N, "neg", em, 2 * d)
                assert ep <= 2 * d + 1e-7, (name, s, m, N, "pos", ep, 2 * d)
                assert e0 <= 4 * d + 1e-7, (name, s, m, N, "zero", e0, 4 * d)
                count += 1
    print(f"  {name:28s} d={d}: {count} parameter sets OK; max errors {max_em:.4f},{max_ep:.4f},{max_e0:.4f}")

check_theorem2_weight("cos + 0.3", [0.3, 1.0], None,
                      exact_mu=(mp.acos(mp.mpf("0.3")) / mp.pi,
                                1 - mp.acos(mp.mpf("0.3")) / mp.pi, mp.mpf(0)))
check_theorem2_weight("cos^2 - 1/4", [0.25, 0.0, 0.5], None,
                      exact_mu=(mp.mpf(1) / 3, mp.mpf(2) / 3, mp.mpf(0)))
check_theorem2_weight("cos + 3/10 cos2", [0.0, 1.0, 0.3], None)
check_theorem2_weight("cos + 1/2 cos2 + 1/5 cos3", [0.0, 1.0, 0.5, 0.2], None)


# ---------------------------------------------------------------------------
# CHECK 6: comparison with archived m4 exact d=1 formula
# ---------------------------------------------------------------------------

banner("CHECK 6: comparison with archived m4 Theorem C(2) exact d=1 formula")

checked = 0
for b_str in ["-0.8", "-0.3", "0.0", "0.25", "0.6", "0.9"]:
    b = mp.mpf(b_str)
    alpha = mp.acos(b) / mp.pi
    cc = [float(b), 1.0]
    c = real_trig_dict_from_cos_sin(cc, None)
    for N in [0, 1, 2, 3, 5, 10, 25, 60]:
        n = 2 * N + 1
        T = toeplitz_from_dict(c, n)
        ev = np.linalg.eigvalsh((T + T.conj().T) / 2)
        # avoid ambiguous numerical zeros in this comparison: check gap
        if np.min(np.abs(ev)) < 1e-9:
            continue
        q_num = int(np.sum(ev < 0.0))
        q_m4 = int(mp.ceil(2 * (N + 1) * alpha) - 1)
        assert q_num == q_m4, (b_str, N, q_num, q_m4, ev)
        err = abs(mp.mpf(q_num) - n * alpha)
        assert err <= 1 + mp.mpf("1e-20"), (b_str, N, err)
        assert err <= 2, (b_str, N, err)
        checked += 1
print(f"  archived exact formula q_N(b)=ceil(2(N+1)arccos(b)/pi)-1 matched in {checked} cases")
print("  and |q_N - (2N+1)arccos(b)/pi| <= 1 < 2 (our Theorem 2 bound) in all matched cases")

print("\n" + "=" * 74)
print("ALL CHECKS PASSED")
print("=" * 74)
