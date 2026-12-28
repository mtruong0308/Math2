"""Extrapolate  a_eta(phi) = lim_{Q->inf} 2 S_true(Q)/T(Q),  T(Q)=.5 log(2 phi Q+1),

with S_true(Q) = sum_{q<=Q} W_q 1{delta_q > q/Q}.   [exact O(1) reduction, see reduction.md]

The function has a sawtooth in log Q with period log(phi^4) (successive above-phi convergents
q_n enter the admissible set at Q ~ sqrt5 q_n^2, and q_{n+2}/q_n = phi^2).  We therefore use
the *period-averaged logarithmic density*

    L(Q) = 4 (S(Q) - S(Q/phi^4)) / log(phi^4),

which is the natural Riemann-sum estimator of lim 4 S(Q)/log Q, and fit L(Q) = L_inf + b/log Q.

The same estimator applied to the convergents-only sum has the exactly computable limit
    L_conv = 4 * W_inf * (1/(4 log phi)) = 0.6856...     (W_inf = (2phi/sqrt5)^{-3})
which validates the extrapolation method.
"""
import numpy as np
from fast_sum import weights_phi

LD = np.longdouble
R = float((1 + np.sqrt(LD(5))) / 2)
RLD = (1 + np.sqrt(LD(5))) / 2
LNPHI = float(np.log((1 + np.sqrt(LD(5))) / 2))
PER = 4 * LNPHI          # log(phi^4)


def conv_list(Qmax):
    F = [0, 1]
    while F[-1] <= Qmax:
        F.append(F[-1] + F[-2])
    return [(F[i], F[i + 1]) for i in range(2, len(F) - 1) if i % 2 == 0 and F[i] <= Qmax]


def scan(Qmax, grid, chunk=25_000_000):
    grid = np.array(sorted(grid), dtype=np.int64)
    ng = len(grid)
    acc = np.zeros(ng + 1)
    for q0 in range(1, Qmax + 1, chunk):
        q1 = min(q0 + chunk - 1, Qmax)
        q = np.arange(q0, q1 + 1, dtype=np.int64)
        w, d = weights_phi(q)
        theta = q.astype(LD) / d
        it = np.searchsorted(grid, theta, side='right')
        acc += np.bincount(it, weights=np.asarray(w, dtype=np.float64), minlength=ng + 1)[:ng + 1]
    return grid, np.cumsum(acc)[:ng]


def S_conv_at(Q, conv):
    s = LD(0)
    for (q, p) in conv:
        if q <= Q:
            d = LD(p) - LD(q) * RLD
            if d > LD(q) / LD(int(Q)):
                s += 1 / (d * (2 * RLD * LD(q) + d)) ** 3
    return float(s)


if __name__ == "__main__":
    import sys
    Qmax = int(float(sys.argv[1]))
    npt = int(sys.argv[2]) if len(sys.argv) > 2 else 900
    grid = sorted(set(int(round(10 ** (k / npt * np.log10(Qmax)))) for k in range(1, npt + 1)))
    G, S = scan(Qmax, grid)
    Gf = G.astype(np.float64)
    # locate Q/phi^4 on the grid (interpolate in log Q: S is piecewise constant, so take the
    # grid point just below Q/phi^4 and correct by the (small) number of crossings is not done;
    # instead choose the grid so that Q/phi^4 is itself a grid point: use a geometric grid of
    # ratio phi^4/m.  Here we simply interpolate S linearly in log Q, accurate to O(grid step).
    j = np.searchsorted(Gf, Gf / np.exp(PER), side='right') - 1
    j = np.maximum(j, 0)
    Sshift = S[j]
    L = 4 * (S - Sshift) / PER
    conv = conv_list(Qmax)
    print("#     Q          T(Q)       S_true(Q)     L(Q)        2S/T       L_conv(Q)   2Sconv/T   nconv")
    for k in range(0, len(G), max(1, len(G) // 40)):
        Q = int(G[k])
        T = 0.5 * float(np.log(2 * R * Q + 1))
        Sc = S_conv_at(Q, conv)
        Lc = 4 * (Sc - S_conv_at(int(Q / np.exp(PER)), conv)) / PER
        print(f"{Q:12d} {T:10.5f} {S[k]:13.8f} {L[k]:12.8f} {2*S[k]/T:10.6f} "
              f"{Lc:12.8f} {2*Sc/T:10.6f} {sum(1 for c in conv if c[0]<=Q):4d}")
    # least squares fit of L against 1/log Q over the upper half
    mask = np.array([int(G[k]) >= Qmax // 1000 for k in range(len(G))])
    x = 1 / np.log(Gf[mask])
    y = np.array(L)[mask]
    A = np.vstack([np.ones_like(x), x]).T
    coef, res, *_ = np.linalg.lstsq(A, y, rcond=None)
    print(f"\n# fit L(Q) = a + b/log Q over Q>=Qmax/1000:  a={coef[0]:.6f}  b={coef[1]:.4f}")
    # same for convergents only
    convall = conv
    Lcv = []
    for k in range(len(G)):
        Q = int(G[k])
        Sc = S_conv_at(Q, convall)
        Lcv.append(4 * (Sc - S_conv_at(max(1, int(Q / np.exp(PER))), convall)) / PER)
    Lcv = np.array(Lcv)
    y2 = Lcv[mask]
    coef2, *_ = np.linalg.lstsq(A, y2, rcond=None)
    print(f"# fit convergents-only:                    a={coef2[0]:.6f}  b={coef2[1]:.4f}   (exact a = 0.6856...)")
