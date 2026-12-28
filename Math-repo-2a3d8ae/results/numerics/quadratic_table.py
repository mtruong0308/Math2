"""a_eta(r) for quadratic irrationals r = (P + sqrt(D))/Q0, by the exact reduction
(reduction.md) with exact integer arithmetic for delta_q and a period-averaged
log-density estimator.

    Phi_r(T) = 2 S(Q) + R,  |R| <= 2 zeta(3)^2 (2r)^{-3},
    S(Q) = sum_{q < Q delta_q} W_q,  delta_q = ceil(q r) - q r,  W_q = (delta_q(2rq+delta_q))^{-3},
    a_eta = lim 4 S(Q)/log(2rQ+1).

delta_q: with u = isqrt(D q^2), n = P q,  p = (n+u)//Q0 + 1 = ceil(q r)  (exact, since
q sqrt(D) is irrational), and with N1 = p Q0 - n:
    delta_q = (N1^2 - D q^2) / ( Q0 (N1 + q sqrt D) )      [exact integer numerator].

Estimator L(Q) = 4 (S(Q) - S(Q/rho))/log rho with rho = U^4, U = lim q_{n+L}/q_n = eps the
fundamental unit of the continued fraction (L = period length); this is the sawtooth period.
"""
import numpy as np
import mpmath as mpm

mpm.mp.dps = 40
LD = np.longdouble


def cf_exact(P0, D, Q0, N):
    """exact partial quotients of (P0+sqrt D)/Q0 by the standard integer recursion."""
    from math import isqrt
    a = []
    P, Q = P0, Q0
    for _ in range(N):
        s = isqrt(D)
        ak = (P + s) // Q          # floor((P+sqrt D)/Q), sqrt D irrational
        a.append(ak)
        P = ak * Q - P
        Q = (D - P * P) // Q
        if Q == 0:
            break
    return a


def convergents(a):
    pm, p = 1, a[0]
    qm, q = 0, 1
    out = [(p, q)]
    for ai in a[1:]:
        pm, p = p, ai * p + pm
        qm, q = q, ai * q + qm
        out.append((p, q))
    return out


def period_len(a):
    for L in range(1, len(a) // 2):
        if all(a[i] == a[i + L] for i in range(1, len(a) - L)):
            return L
    return None


def weights_quad(P, D, Q0, q, r_ld, sqD_ld):
    q = q.astype(np.int64)
    qq = D * q * q
    u = np.floor(q.astype(LD) * sqD_ld).astype(np.int64)
    for _ in range(2):
        u += (qq >= (u + 1) * (u + 1)).astype(np.int64)
        u -= (qq < u * u).astype(np.int64)
    n = P * q
    p = (n + u) // Q0 + 1
    N1 = p * Q0 - n
    N1L = N1.astype(LD)
    num = N1L * N1L - LD(qq)
    d = num / (LD(Q0) * (N1L + q.astype(LD) * sqD_ld))
    return 1 / (d * (2 * r_ld * q.astype(LD) + d)) ** 3, d


def scan_quad(P, D, Q0, Qmax, rho, m=16, chunk=20_000_000):
    r_ld = (LD(P) + LD(D) ** LD(0.5)) / LD(Q0)
    sqD_ld = LD(D) ** LD(0.5)
    nmax = int(np.floor(m * np.log(Qmax) / np.log(rho))) + 1
    grid = np.array(sorted(set(int(round(rho ** (k / m))) for k in range(1, nmax + 1))), dtype=np.int64)
    ng = len(grid)
    acc = np.zeros(ng + 1)
    for q0 in range(1, Qmax + 1, chunk):
        q1 = min(q0 + chunk - 1, Qmax)
        q = np.arange(q0, q1 + 1, dtype=np.int64)
        w, d = weights_quad(P, D, Q0, q, r_ld, sqD_ld)
        theta = q.astype(LD) / d
        it = np.searchsorted(grid, theta, side='right')
        acc += np.bincount(it, weights=np.asarray(w, dtype=np.float64), minlength=ng + 1)[:ng + 1]
    return grid, np.cumsum(acc)[:ng], r_ld


def run(name, P, D, Q0, Qmax):
    a = cf_exact(P, D, Q0, 60)
    L = period_len(a)
    conv = convergents(a)
    U = float(mpm.mpf(conv[30 + L][1]) / conv[30][1]) if L else None
    assert L, a
    rho = U ** 4.0                # safe period: U = q_{n+L}/q_n -> eps, so U^4 = eps^4 is a multiple of the sawtooth period
    G, S, r_ld = scan_quad(P, D, Q0, Qmax, rho)
    m = 16
    Ll = 4 * (S[m:] - S[:-m]) / np.log(rho)
    Qs = G[m:]
    sel = Qs >= Qmax / 1000
    Lp = Ll[sel]
    print(f"{name:14s} r={float(r_ld):.9f}  L_cf={L}  U={U:.6f}  rho={rho:.4f}  "
          f"S(Qmax)={S[-1]:.6f}  L plateau: median={np.median(Lp):.7f} "
          f"[{Lp.min():.7f},{Lp.max():.7f}] n={len(Lp)}")
    return np.median(Lp)


if __name__ == "__main__":
    import sys
    Qmax = int(float(sys.argv[1])) if len(sys.argv) > 1 else 100_000_000
    cases = [("sqrt2", 0, 2, 1), ("sqrt3", 0, 3, 1), ("sqrt5", 0, 5, 1), ("sqrt6", 0, 6, 1),
             ("sqrt7", 0, 7, 1), ("sqrt10", 0, 10, 1), ("1+sqrt2", 1, 2, 1),
             ("2+sqrt3", 2, 3, 1), ("(1+sqrt13)/2", 1, 13, 2),
             ("phi=(1+sqrt5)/2", 1, 5, 2)]
    res = {}
    for (nm, P, D, Q0) in cases:
        res[nm] = run(nm, P, D, Q0, Qmax)
    print()
    print("SUMMARY  (numerical, error ~1e-5;  phi=0.704479 is the exact-value cross-check)")
    for k, v in res.items():
        print(f"  a_eta({k:16s}) = {v:.6f}")
