#!/usr/bin/env python3
"""
Deterministic verification for:
  Real-order matrix monotonicity and convexity on the positive-definite cone
Member m2, swarm smy54xc8w, direction d7.

Run with: python3 verify.py
The saved output is verification_output.txt and ends with ALL CHECKS PASSED.
"""
import sys
import numpy as np
import mpmath as mp
import sympy as sp

TOL = 1e-9


def check(cond, msg):
    if not cond:
        print("FAIL:", msg)
        raise AssertionError(msg)
    print("PASS:", msg)


def powm(A, p, tol=1e-9):
    """Spectral power for a real symmetric positive semidefinite matrix."""
    A = np.asarray(A, dtype=float)
    A = 0.5 * (A + A.T)
    w, V = np.linalg.eigh(A)
    if w.min() < -tol:
        raise ValueError(f"matrix not PSD; min eig {w.min()}")
    w = np.maximum(w, 0.0)
    return (V * (w ** p)) @ V.T


def rand_pd(rng, n=3):
    X = rng.standard_normal((n, n))
    return X @ X.T + (0.5 + rng.random()) * np.eye(n)


def main():
    print("=== 1. Negative-order integral identity (1.2) ===")
    mp.mp.dps = 70
    max_rel = mp.mpf("0")
    # Substitute s = v^4 to remove the endpoint algebraic singularity at v=0.
    # For p in {-1/4,-1/2,-3/4}, 3+4p is a nonnegative integer.
    for p in [mp.mpf(-1) / 4, mp.mpf(-1) / 2, mp.mpf(-3) / 4]:
        for t in [mp.mpf("0.2"), mp.mpf(1), mp.mpf(3)]:
            lhs = mp.power(t, p)
            val = mp.quad(
                lambda v: 4 * mp.power(v, 3 + 4 * p) / (t + mp.power(v, 4)),
                [0, 1, mp.inf],
            )
            rhs = (-mp.sin(mp.pi * p) / mp.pi) * val
            rel = abs(lhs - rhs) / abs(lhs)
            max_rel = max(max_rel, rel)
    check(max_rel < mp.mpf("1e-40"),
          f"integral identity (1.2) relative error < 1e-40 (max={mp.nstr(max_rel, 5)})")

    print("\n=== 2. Sufficiency on random positive-definite matrices ===")
    rng = np.random.default_rng(20251027)
    negative_p = [-0.25, -0.5, -0.75, -1.0]
    # monotonicity decreasing for -1 <= p <= 0
    worst = 1e9
    for p in negative_p:
        for _ in range(12):
            A = rand_pd(rng, 3)
            C = rand_pd(rng, 3)
            B = A + C  # A <= B
            D = powm(A, p) - powm(B, p)  # must be >= 0 for nonincreasing
            worst = min(worst, np.linalg.eigvalsh(0.5 * (D + D.T))[0])
    check(worst > -1e-8,
          f"random monotonicity A<=B => A^p>=B^p for p in {negative_p} (worst eig={worst:.3e})")

    # resolvent map at s=1.3: decreasing and convex
    worst_dec = 1e9
    worst_conv = 1e9
    for _ in range(12):
        A = rand_pd(rng, 3)
        C = rand_pd(rng, 3)
        B = A + C
        sres = 1.3
        IA = np.linalg.inv(A + sres * np.eye(3))
        IB = np.linalg.inv(B + sres * np.eye(3))
        D = IA - IB  # must be >= 0
        worst_dec = min(worst_dec, np.linalg.eigvalsh(0.5 * (D + D.T))[0])
        Mid = 0.5 * (A + B)
        S = 0.5 * (IA + IB) - np.linalg.inv(Mid + sres * np.eye(3))
        worst_conv = min(worst_conv, np.linalg.eigvalsh(0.5 * (S + S.T))[0])
    check(worst_dec > -1e-8 and worst_conv > -1e-8,
          f"random resolvent monotonicity/convexity checks passed "
          f"(worst dec={worst_dec:.3e}, conv={worst_conv:.3e})")

    # convexity for -1 <= p <= 0 and 1 <= p <= 2
    convex_p = negative_p + [1.25, 1.5, 1.75, 2.0]
    worst = 1e9
    for p in convex_p:
        for _ in range(12):
            A = rand_pd(rng, 3)
            B = rand_pd(rng, 3)
            S = 0.5 * (powm(A, p) + powm(B, p)) - powm(0.5 * (A + B), p)
            worst = min(worst, np.linalg.eigvalsh(0.5 * (S + S.T))[0])
    check(worst > -1e-7,
          f"random convexity slack >= 0 for p in {convex_p} (worst eig={worst:.3e})")

    print("\n=== 3. Scalar convexity/concavity failures ===")
    for p in [0.1, 0.25, 0.5, 0.75, 0.9]:
        check(2.0 ** p > 0.5 * (1.0 + 3.0 ** p) + 1e-12,
              f"0<p<1 strict scalar concavity => convexity fails at p={p}")
    for p in [-2.0, -1.5, -1.0, -0.5, 1.1, 1.5, 2.5, 3.0]:
        check(2.0 ** p < 0.5 * (1.0 + 3.0 ** p) - 1e-12,
              f"p<0 or p>1 scalar convexity => concavity fails at p={p}")

    print("\n=== 4. Positive-definite monotonicity counterexamples ===")
    c = 0.5
    s = np.sqrt(1.0 - c * c)
    v = np.array([[c], [s]])
    A0 = np.diag([1.0, 0.0])
    B0 = A0 + v @ v.T
    eps_mono = 1e-2
    A_eps = A0 + eps_mono * np.eye(2)
    B_eps = B0 + eps_mono * np.eye(2)
    check(np.linalg.eigvalsh(A_eps)[0] > 0 and np.linalg.eigvalsh(B_eps)[0] > 0,
          "monotonicity perturbed pair A_eps, B_eps is positive definite")
    check(np.linalg.eigvalsh(B_eps - A_eps)[0] > -1e-12,
          "monotonicity perturbed pair satisfies A_eps <= B_eps")

    for q in [1.1, 1.5, 2.0, 3.0, 5.0]:
        det_formula = (1.0 - c * c) * (
            (1.0 - c * c) ** (q - 1.0)
            - 0.5 * ((1.0 + c) ** (q - 1.0) + (1.0 - c) ** (q - 1.0))
        )
        check(det_formula < 0.0,
              f"archived singular determinant formula (3.1) < 0 at q={q}")
        D = powm(B_eps, q) - powm(A_eps, q)
        lam_min = np.linalg.eigvalsh(0.5 * (D + D.T))[0]
        check(lam_min < 0.0,
              f"B_eps^q - A_eps^q has negative eigenvalue at q={q} (min={lam_min:.3e})")
        # inversion gives failure of nonincreasing monotonicity at p=-q
        X = np.linalg.inv(B_eps)
        Y = np.linalg.inv(A_eps)
        check(np.linalg.eigvalsh(Y - X)[0] > -1e-9,
              f"inverted pair satisfies X<=Y for q={q}")
        Dneg = powm(X, -q) - powm(Y, -q)  # must be >=0 if decreasing; fails if negative eig
        lam_min_neg = np.linalg.eigvalsh(0.5 * (Dneg + Dneg.T))[0]
        check(lam_min_neg < 0.0,
              f"t^(-q) fails nonincreasing monotonicity on inverted pair at q={q}")

    print("\n=== 5. Convexity counterexample for p>2 ===")
    # Symbolic trace/determinant check for M_lambda in (3.2)
    lam_sym = sp.symbols("lam", positive=True)
    Ms = sp.Matrix([[lam_sym / 2 + sp.Rational(1, 4), sp.Rational(1, 4)],
                    [sp.Rational(1, 4), sp.Rational(1, 4)]])
    check(sp.simplify(Ms.trace() - (lam_sym + 1) / 2) == 0,
          "symbolic trace of M_lambda equals (lambda+1)/2")
    check(sp.simplify(Ms.det() - lam_sym / 8) == 0,
          "symbolic determinant of M_lambda equals lambda/8")

    for p in [2.01, 2.05, 2.1, 2.5, 3.0, 4.0, 5.0, 10.0]:
        lam = 2.0 * (4.0 ** (p / (p - 2.0))) - 1.0
        sq = np.sqrt(lam * lam + 1.0)
        alpha = 1.0 / (2.0 * sq * (sq + lam))  # stable form of (3.5)
        rp = (lam + 1.0 + sq) / 4.0
        bound = alpha * (rp ** p)
        check(bound > 0.25 + 1e-12,
              f"p={p}: alpha_lambda r_+^p = {bound:.6g} > 1/4")
        check(bound >= 2.0 ** (p - 4.0) * (1.0 - 1e-10),
              f"p={p}: alpha_lambda r_+^p >= 2^(p-4)")

    for p in [2.5, 3.0, 4.0, 5.0, 10.0]:
        lam = 2.0 * (4.0 ** (p / (p - 2.0))) - 1.0
        A = np.diag([1.0, 0.0])
        Q = 0.5 * np.ones((2, 2))
        B = lam * Q
        M = 0.5 * (A + B)
        S = 0.5 * (powm(A, p) + powm(B, p)) - powm(M, p)
        vv = np.array([1.0, -1.0]) / np.sqrt(2.0)
        q0 = float(vv @ S @ vv)
        lam_min = np.linalg.eigvalsh(0.5 * (S + S.T))[0]
        check(q0 < -1e-8 and lam_min < 0.0,
              f"p={p}: projection-family slack has negative eig and <v,Sv>={q0:.6g}")

        sq = np.sqrt(lam * lam + 1.0)
        alpha = 1.0 / (2.0 * sq * (sq + lam))
        rp = (lam + 1.0 + sq) / 4.0
        bound = alpha * (rp ** p)
        delta = bound - 0.25
        eps = min(1.0, delta / (8.0 * p * ((lam + 2.0) ** (p - 1.0))))
        Ae = A + eps * np.eye(2)
        Be = B + eps * np.eye(2)
        check(np.linalg.eigvalsh(Ae)[0] > 0 and np.linalg.eigvalsh(Be)[0] > 0,
              f"p={p}: perturbed pair is positive definite (eps={eps:.3e})")
        Se = 0.5 * (powm(Ae, p) + powm(Be, p)) - powm(0.5 * (Ae + Be), p)
        mine = np.linalg.eigvalsh(0.5 * (Se + Se.T))[0]
        check(mine < 0.0,
              f"p={p}: positive-definite perturbed slack has negative eig ({mine:.3e})")

    print("\n=== 6. Convexity counterexample for p<-1 ===")
    for q in [1.01, 1.05, 1.2, 1.5, 2.0, 5.0]:
        p = -q
        sigma = min(0.5, 2.0 * (q - 1.0) / (q * (q + 1.0)))
        lhs = (1.0 - sigma / 2.0) ** (q + 1.0)
        rhs = 1.0 - sigma
        check(lhs < rhs,
              f"q={q}: sigma_q={sigma:.8g} satisfies (1-sigma/2)^(q+1)<1-sigma")
        cq = np.sqrt(1.0 - sigma)
        sqv = np.sqrt(sigma)
        U = np.array([[cq, -sqv], [sqv, cq]])
        r = 1e-9
        d = 1e9
        A = np.diag([1.0, r])
        B = U @ np.diag([1.0, d]) @ U.T
        C = 0.5 * (A + B)
        Ap = np.diag([1.0, r ** p])
        Bp = U @ np.diag([1.0, d ** p]) @ U.T
        Cp = powm(C, p)
        S = 0.5 * (Ap + Bp) - Cp
        S11 = float(S[0, 0])
        Lr = 1.0 - sigma / 2.0 - (1.0 - sigma) * (
            1.0 - sigma / 2.0 + r * sigma / 2.0
        ) ** (-q)
        check(S11 < 0.0,
              f"q={q}: (S_r,d)_{{11}} = {S11:.6e} < 0")
        mine = np.linalg.eigvalsh(0.5 * (S + S.T))[0]
        check(mine < 0.0,
              f"q={q}: S_r,d has a negative eigenvalue ({mine:.6e})")
        check(abs(S11 - Lr) <= 1e-3 * abs(Lr) + 1e-12,
              f"q={q}: finite-(r,d) entry agrees with limit (3.20) "
              f"(diff={abs(S11 - Lr):.3e})")
        # Negative (1,1) entry directly certifies non-PSD

    print("\n=== 7. Order-n independence by embedding ===")
    p = 3.0
    lam = 2.0 * (4.0 ** (p / (p - 2.0))) - 1.0
    A2 = np.diag([1.0, 0.0])
    Q2 = 0.5 * np.ones((2, 2))
    B2 = lam * Q2
    sq = np.sqrt(lam * lam + 1.0)
    alpha = 1.0 / (2.0 * sq * (sq + lam))
    rp = (lam + 1.0 + sq) / 4.0
    eps = (alpha * rp ** p - 0.25) / (8.0 * p * ((lam + 2.0) ** (p - 1.0)))
    A2e = A2 + eps * np.eye(2)
    B2e = B2 + eps * np.eye(2)
    A3 = np.block([[A2e, np.zeros((2, 1))], [np.zeros((1, 2)), np.ones((1, 1))]])
    B3 = np.block([[B2e, np.zeros((2, 1))], [np.zeros((1, 2)), np.ones((1, 1))]])
    S3 = 0.5 * (powm(A3, p) + powm(B3, p)) - powm(0.5 * (A3 + B3), p)
    mine3 = np.linalg.eigvalsh(0.5 * (S3 + S3.T))[0]
    check(mine3 < 0.0,
          f"embedded 3x3 p=3 slack has negative eigenvalue ({mine3:.3e})")

    print("\n=== 8. Summary ===")
    print("All analytic identities and explicit counterexamples verified.")
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
