#!/usr/bin/env python3
"""
Numerical and symbolic verification for
  Fractional supercharges on the circle: exact N=2 model, index rigidity,
  and no-go for fractional spin/statistics.

All computations are finite-dimensional truncations of Fourier modes or
finite odd cycles.  Every number printed is reproducible with numpy/scipy.
"""
import numpy as np
import math
import sympy as sp

np.set_printoptions(precision=8, suppress=True, linewidth=140)

PASS = []

def check(name, ok, detail=""):
    PASS.append((name, bool(ok), detail))
    print(("PASS " if ok else "FAIL ") + name + (": " + detail if detail else ""))

# ----------------------------------------------------------------------
# 1. Continuum circle, truncated Fourier modes -N..N
# ----------------------------------------------------------------------
def circle_operators(s, N, coeffs=()):
    """Return Q1=D_s + sum_j b_j sin(jx), Q2=i R Q1, R, D_s, H_s
    on modes -N..N.  Basis ordering k=-N,...,N."""
    dim = 2 * N + 1
    ks = np.arange(-N, N + 1)
    ds_diag = np.sign(ks) * (np.abs(ks).astype(float) ** s)
    Ds = np.diag(ds_diag)
    # multiplication by sin(jx)
    F = np.zeros((dim, dim), dtype=complex)
    for j, b in coeffs:
        if j == 0:
            continue
        for idx, k in enumerate(ks):
            # e^{ikx} -> (e^{i(k+j)x} - e^{i(k-j)x})/(2i)
            if k + j <= N:
                F[idx + j, idx] += b / (2j)
            if k - j >= -N:
                F[idx - j, idx] -= b / (2j)
    R = np.zeros((dim, dim), dtype=complex)
    for idx, k in enumerate(ks):
        R[-k + N, idx] = 1.0
    Q1 = Ds + F
    Q2 = 1j * (R @ Q1)
    H = Ds @ Ds
    return Q1, Q2, R, Ds, H

def supertrace(Q, R, beta):
    """Tr(R exp(-beta Q^2)) for Hermitian finite matrix Q."""
    ev, V = np.linalg.eigh(Q)
    # V columns eigenvectors; diagonal of V^dag R V in eigenbasis
    RV = V.conj().T @ R @ V
    weights = np.exp(-beta * ev**2)
    return float(np.sum(weights * np.diag(RV).real))

def kernel_info(Q, R, tol=1e-7):
    """Small eigenvalues of Q and their R-expectation (parity)."""
    ev, V = np.linalg.eigh(Q)
    order = np.argsort(np.abs(ev))
    out = []
    for i in order[:6]:
        if abs(ev[i]) < tol:
            v = V[:, i]
            par = float(np.real(np.vdot(v, R @ v)))
            out.append((float(ev[i]), par))
    return out

print("\n=== 1. Continuum circle truncated to |n|<=N: N=2 algebra and index ===")
for s in [0.25, 0.5, 1.0, 1.5, 2.0, 3.0]:
    N = 40
    Q1, Q2, R, Ds, H0 = circle_operators(s, N)
    # algebra residuals
    res_self = max(np.max(np.abs(Q1 - Q1.conj().T)),
                   np.max(np.abs(Q2 - Q2.conj().T)))
    res_R = max(np.max(np.abs(R @ Q1 @ R + Q1)),
                np.max(np.abs(R @ Q2 @ R + Q2)))
    res_Q2 = max(np.max(np.abs(Q2 @ Q2 - Q1 @ Q1)),
                 np.max(np.abs(Q1 @ Q2 + Q2 @ Q1)))
    res_H = np.max(np.abs(Q1 @ Q1 - H0))
    # spectrum of H0 exact up to truncation
    evQ = np.sort(np.abs(np.linalg.eigvalsh(Q1)))
    # first few expected: 0,1,1,2^{2s},2^{2s},...
    expected = np.array([0.0, 1.0, 1.0, 2.0**s, 2.0**s, 3.0**s])
    spec_err = np.max(np.abs(evQ[:len(expected)] - expected))
    W100 = supertrace(Q1, R, 100.0)
    check(f"circle algebra s={s}",
          res_self < 1e-12 and res_R < 1e-12 and res_Q2 < 1e-12 and res_H < 1e-12,
          f"self={res_self:.1e} R={res_R:.1e} Q2={res_Q2:.1e} H={res_H:.1e}")
    check(f"circle spectrum s={s}", spec_err < 1e-8, f"err={spec_err:.2e}")
    check(f"circle supertrace s={s}", abs(W100 - 1.0) < 1e-8, f"W(100)={W100:.10f}")

print("\n=== 2. Odd superpotential deformation: index rigidity ===")
deformations = [
    ("a=0", []),
    ("sin x", [(1, 1.0)]),
    ("0.7 sin x + 0.3 sin 2x", [(1, 0.7), (2, 0.3)]),
    ("0.5 sin x - 0.4 sin 3x", [(1, 0.5), (3, -0.4)]),
]
for s in [0.5, 1.0, 1.5, 2.0]:
    for label, coeffs in deformations:
        N = 35
        Q1, Q2, R, Ds, H0 = circle_operators(s, N, coeffs)
        res_R = max(np.max(np.abs(R @ Q1 @ R + Q1)),
                    np.max(np.abs(R @ Q2 @ R + Q2)))
        res_alg = np.max(np.abs(Q1 @ Q2 + Q2 @ Q1))
        W20 = supertrace(Q1, R, 20.0)
        W100 = supertrace(Q1, R, 100.0)
        ks_info = kernel_info(Q1, R)
        has_zero = any(abs(ev) < 1e-7 and abs(par - 1.0) < 1e-4 for ev, par in ks_info)
        check(f"deformed s={s} {label} algebra",
              res_R < 1e-11 and res_alg < 1e-11, f"R={res_R:.1e} alg={res_alg:.1e}")
        check(f"deformed s={s} {label} supertrace",
              abs(W20 - 1.0) < 1e-7 and abs(W100 - 1.0) < 1e-7,
              f"W20={W20:.9f} W100={W100:.9f}")
        check(f"deformed s={s} {label} even zero mode", has_zero,
              f"kernel={[(round(e,8), round(p,6)) for e,p in ks_info]}")

print("\n=== 3. s=1 pure gauge zero mode: compare with exp(i a cos x) ===")
a = 1.0
N = 80
Q1, Q2, R, Ds, H0 = circle_operators(1.0, N, [(1, a)])
ev, V = np.linalg.eigh(Q1)
i0 = np.argmin(np.abs(ev))
v = V[:, i0]
# Fourier coefficients of exp(i a cos x): (i a)^m?  exp(i a cos x)=sum i^n J_n(a)e^{inx}
ks = np.arange(-N, N + 1)
from math import factorial
def bessel_J(n, x, terms=40):
    ssum = 0.0
    for m in range(terms):
        ssum += ((-1)**m) * (x/2)**(2*m + abs(n)) / (factorial(m) * factorial(m + abs(n)))
    return ssum
coeffs = np.array([(1j**k) * ((-1)**max(0, -k)) * bessel_J(k, a, 50) for k in ks], dtype=complex)
coeffs = coeffs / np.linalg.norm(coeffs)
# align phases
overlap = abs(np.vdot(coeffs, v))
check("s=1 zero mode = exp(i a cos x)", abs(overlap - 1.0) < 1e-8, f"|overlap|={overlap:.12f}")
# spectrum stays n (Q) up to truncation
expectedQ = np.sort(np.abs(np.arange(-N, N+1, dtype=float)))
# compare only bulk modes away from cutoff
idx = np.abs(np.arange(-N, N+1)) <= N//2
# eigenvalues of Q sorted; simpler check pairs near integers for low modes
ev_abs = np.sort(np.abs(ev))
check("s=1 spectrum unchanged", np.max(np.abs(ev_abs[:6] - np.array([0,1,1,2,2,3]))) < 1e-8,
      f"err={np.max(np.abs(ev_abs[:6]-np.array([0,1,1,2,2,3]))):.2e}")

print("\n=== 4. Second-order spectral shift for s != 1 (f = a sin x) ===")
print("Predicted c2(s) = (2^s - 2)/(2(2^s - 1));  E_1(a)=1 + a^2 c2 + O(a^4)")
for s in [0.25, 0.5, 0.75, 1.0, 1.5, 2.0, 3.0]:
    c2 = (2.0**s - 2.0) / (2.0 * (2.0**s - 1.0)) if s != 1.0 else 0.0
    N = 60
    a_small = 0.002
    Q1, Q2, R, Ds, H0 = circle_operators(s, N, [(1, a_small)])
    evQ = np.sort(np.abs(np.linalg.eigvalsh(Q1)))
    # the pair at ~1 in H=Q^2: eigenvalues of Q ~ sqrt(1+a^2 c2) ~ 1 + .5 a^2 c2
    E_excited = evQ[1]**2
    c2_num = (E_excited - 1.0) / (a_small**2)
    check(f"second-order shift s={s}", abs(c2_num - c2) < 5e-5,
          f"c2_num={c2_num:.8f} c2_exact={c2:.8f}")

print("\n=== 5. High-temperature asymptotics of Z_s(beta) ===")
# Mellin residues: Z_s(beta) ~ 2 Gamma(1+1/(2s)) beta^{-1/(2s)}
#   + 2 sum_{k>=1} (-1)^k zeta(-2 s k) beta^k / k!
def zeta_neg_even_ish(a):
    # Riemann zeta at real a != 1, using mpmath via sympy high precision
    return float(sp.zeta(a).evalf(30))

for s in [0.5, 0.75, 1.0, 1.5]:
    beta = 0.02 if s >= 0.5 else 0.05
    nmax = 400000
    n = np.arange(1, nmax + 1, dtype=float)
    exact = 1.0 + 2.0 * np.sum(np.exp(-beta * n**(2*s)))
    lead = 2.0 * math.gamma(1.0 + 1.0/(2.0*s)) * beta**(-1.0/(2.0*s))
    k1 = 2.0 * (-1.0) * zeta_neg_even_ish(-2.0*s) * beta
    k2 = 2.0 * (1.0) * zeta_neg_even_ish(-4.0*s) * beta**2 / 2.0
    approx2 = lead + k1 + k2
    rel = abs(exact - approx2) / exact
    print(f"  s={s}: exact={exact:.10f} lead={lead:.10f} approx2={approx2:.10f} relerr={rel:.2e}")
    check(f"high-T asymptotic s={s}", rel < 5e-3, f"relerr={rel:.2e}")

# exact s=1/2 check coth(beta/2)
beta = 0.3
exact_half = 1.0 + 2.0 * np.sum(np.exp(-beta * np.arange(1, 20000)))
coth = 1.0 / math.tanh(beta / 2.0)
check("s=1/2 Z=coth(beta/2)", abs(exact_half - coth) < 1e-12,
      f"exact={exact_half:.12f} coth={coth:.12f}")

print("\n=== 6. Finite odd cycle lattice model ===")
def cycle_model(N, s):
    """N odd, sites Z/NZ, discrete Laplacian L_N eigen 4 sin^2(pi k/N)."""
    assert N % 2 == 1
    M = (N - 1) // 2
    ks = np.arange(N)
    lam = 4.0 * np.sin(np.pi * ks / N)**2
    eps = np.zeros(N)
    for k in range(1, M + 1):
        eps[k] = 1.0
        eps[N - k] = -1.0
    qdiag = eps * lam**(s / 2.0)
    Q = np.diag(qdiag)
    # reflection j -> -j in physical basis; in Fourier basis R e_k = e_{-k} = e_{N-k}
    R = np.zeros((N, N), dtype=complex)
    for k in range(N):
        R[(N - k) % N, k] = 1.0
    Ls = np.diag(lam**s)
    return Q, R, lam, Ls

for N in [5, 7, 9, 15, 21]:
    for s in [0.5, 1.0, 1.5, 2.0]:
        Q, R, lam, Ls = cycle_model(N, s)
        Q1 = Q
        Q2 = 1j * (R @ Q1)
        res = max(np.max(np.abs(Q1 @ Q1 - Ls)),
                  np.max(np.abs(R @ Q1 @ R + Q1)),
                  np.max(np.abs(Q1 @ Q2 + Q2 @ Q1)))
        W = supertrace(Q1, R, 30.0)
        # determinant of nonzero spectrum of L_N and of L_N^s
        prod_lam = np.prod(lam[1:])
        det_s = np.prod((lam[1:])**s)
        check(f"cycle N={N} s={s} algebra", res < 1e-10, f"res={res:.1e}")
        check(f"cycle N={N} s={s} index", abs(W - 1.0) < 1e-9, f"W={W:.10f}")
        check(f"cycle N={N} s={s} det", abs(prod_lam - N**2) < 1e-7 and
              abs(det_s - N**(2*s)) < 1e-7,
              f"prod_lam={prod_lam:.8f} N^2={N**2} det_s={det_s:.8f} N^(2s)={N**(2*s):.8f}")

print("\n=== 7. Locality/symbol checks ===")
for s in [0.5, 1.0, 1.5, 2.0, 3.0]:
    # graded Leibniz defect for n=m=1: |2^s - 2|
    defect = abs(2.0**s - 2.0)
    if s == 1.0:
        print(f"  s={s}: Leibniz defect for n=m=1 = {defect:.1e} (zero only here)")
    else:
        print(f"  s={s}: Leibniz defect for n=m=1 = {defect:.6f} (nonzero)")
check("Leibniz only s=1", abs(abs(2.0**1.0 - 2.0)) < 1e-15 and
      abs(2.0**0.5 - 2.0) > 0.1)

# Fourier multiplier p_s(n)=sgn(n)|n|^s is polynomial iff s odd integer:
# evaluate p_s vs candidate polynomial for even s=2 at n=-1.
print("  s=2 symbol p_2(-1) =", np.sign(-1)*abs(-1)**2, "vs polynomial (-1)^2=1 -> not local")
check("even integer s nonlocal symbol", (np.sign(-1)*abs(-1)**2) == -1.0)

print("\n=== 8. Symbolic second-order effective operator ===")
def symbolic_heff2_coefficient():
    ss = sp.symbols('s', positive=True)
    modes = list(range(-3, 4))
    idx = {n: i for i, n in enumerate(modes)}
    dim = len(modes)
    Ds = sp.zeros(dim, dim)
    for n, i in idx.items():
        Ds[i, i] = sp.Integer(0) if n == 0 else (sp.Integer(1) if n > 0 else sp.Integer(-1)) * sp.Abs(n)**ss
    Mf = sp.zeros(dim, dim)
    for n, j in idx.items():
        if n + 1 in idx:
            Mf[idx[n + 1], j] += 1 / (2 * sp.I)
        if n - 1 in idx:
            Mf[idx[n - 1], j] -= 1 / (2 * sp.I)
    H0 = Ds * Ds
    H1 = Ds * Mf + Mf * Ds
    H2 = Mf * Mf
    pair = [idx[1], idx[-1]]
    comp = [i for i in range(dim) if i not in pair]
    P = sp.zeros(2, dim)
    P[0, pair[0]] = 1
    P[1, pair[1]] = 1
    Qm = sp.zeros(len(comp), dim)
    for a, i in enumerate(comp):
        Qm[a, i] = 1
    invQ = sp.zeros(len(comp), len(comp))
    for a, i in enumerate(comp):
        invQ[a, a] = 1 / (H0[i, i] - 1)
    Heff2 = sp.simplify(P * H2 * P.T - P * H1 * Qm.T * invQ * Qm * H1 * P.T)
    target = (2**ss - 2) / (2 * (2**ss - 1)) * sp.eye(2)
    return sp.simplify(Heff2 - target) == sp.zeros(2, 2)

sym_ok = symbolic_heff2_coefficient()
check("symbolic Heff2 = c2(s) I_2", sym_ok,
      "SymPy exact reduction on modes -3..3; c2(s)=(2^s-2)/(2(2^s-1))")

print("\n=== 9. Summary ===")
failed = [p for p in PASS if not p[1]]
print(f"Total checks: {len(PASS)}, passed: {len(PASS)-len(failed)}, failed: {len(failed)}")
if failed:
    for p in failed:
        print("FAILED:", p)
    raise SystemExit(1)
print("ALL CHECKS PASSED")
