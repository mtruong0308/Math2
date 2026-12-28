"""Amplitude extraction for r = phi.

Dictionary: eta(p/q)=artanh(rq/p) < T  <=>  p - r q > 2 r q/(e^{2T}-1)  <=>  delta_q > q/Q,
with Q := (e^{2T}-1)/(2r), i.e. T = (1/2) log(2 r Q + 1).

Phi(T) = 2 zeta(6) sum_primitive = 2 sum_{all (p,q)}  (problem's (1))
       = 2 sum_q W_q 1{delta_q > q/Q} + O(1),   W_q = (delta_q(2rq+delta_q))^{-3}.

Reported: c2 * S_true(Q)/T(Q) for c2 = 2 (problem's normalisation) and c2 = 1
(the normalisation in which the ray reduction carries zeta(6), not 2 zeta(6)).
"""
import numpy as np
from fast_sum import weights_phi

LD = np.longdouble
R = float((1 + np.sqrt(LD(5))) / 2)
RLD = (1 + np.sqrt(LD(5))) / 2


def convergents_above(Qmax):
    F = [0, 1]
    while F[-1] <= Qmax:
        F.append(F[-1] + F[-2])
    out = []
    for i in range(2, len(F) - 1):
        if i % 2 == 0 and F[i] <= Qmax:
            out.append((F[i], F[i + 1]))     # q, p ; p/q > phi
    return out


def scan(Qmax, grid, chunk=25_000_000):
    """returns S_all[k] = sum_{q<=grid[k]} W_q,  S_true[k] = sum_{q<=grid[k]} W_q 1{delta_q > q/grid[k]}"""
    grid = np.array(sorted(grid), dtype=np.int64)
    ng = len(grid)
    b_all = np.zeros(ng + 1)
    b_true = np.zeros(ng + 1)
    for q0 in range(1, Qmax + 1, chunk):
        q1 = min(q0 + chunk - 1, Qmax)
        q = np.arange(q0, q1 + 1, dtype=np.int64)
        w, d = weights_phi(q)
        w = np.asarray(w, dtype=LD)
        theta = q.astype(LD) / d                     # term contributes while Q > q/delta
        ia = np.searchsorted(grid, q, side='left')   # first grid index with grid >= q
        it = np.searchsorted(grid, theta, side='right')  # first index with grid > theta
        b_all += np.bincount(ia, weights=w.astype(np.float64), minlength=ng + 1)[:ng + 1]
        b_true += np.bincount(it, weights=w.astype(np.float64), minlength=ng + 1)[:ng + 1]
    S_all = np.cumsum(b_all)[:ng]
    S_true = np.cumsum(b_true)[:ng]
    return grid, S_all, S_true


def conv_weights(Qmax):
    """(q, W_q) for above-phi convergents, high precision with mpmath."""
    from mpmath import mp, mpf
    mp.dps = 30
    phi = (1 + mpf(5) ** mpf('0.5')) / 2
    out = []
    for (q, p) in convergents_above(Qmax):
        d = mpf(p) - q * phi
        out.append((q, mpf(p), 1 / (d * (2 * phi * q + d)) ** 3))
    return out


if __name__ == "__main__":
    import sys
    Qmax = int(float(sys.argv[1]))
    ng = int(sys.argv[2]) if len(sys.argv) > 2 else 80
    grid = sorted(set(int(round(10 ** (k / ng * np.log10(Qmax)))) for k in range(1, ng + 1)))
    G, Sall, Stru = scan(Qmax, grid)
    conv = conv_weights(Qmax)
    print("#   Q          T(Q)      2Sall/T    2Strue/T    Sall/T     Strue/T   2Sconv/T   Sconv/T  nconv")
    for k, Q in enumerate(G):
        T = 0.5 * float(np.log(2 * R * int(Q) + 1))
        Sc = LD(0)
        nc = 0
        for (q, p, w) in conv:
            if q <= Q:
                nc += 1
                d = LD(p) - LD(q) * RLD
                if d > LD(q) / LD(int(Q)):
                    Sc += LD(float(w))
        print(f"{int(Q):11d} {T:10.5f} {float(2*Sall[k]/T):10.6f} {float(2*Stru[k]/T):10.6f} "
              f"{float(Sall[k]/T):9.6f} {float(Stru[k]/T):9.6f} {float(2*Sc/T):10.6f} {float(Sc/T):9.6f}  {nc}")
