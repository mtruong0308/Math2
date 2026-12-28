"""Certified-style numerical limits

    a_eta(r) = lim_{Q->inf} 2 S_true(Q)/T(Q),    T(Q) = (1/2) log(2 r Q + 1),
    S_true(Q) = sum_{q<=Q} W_q 1{delta_q > q/Q},   W_q = (delta_q(2rq+delta_q))^{-3},

for r = phi and r = sqrt2, from the exact O(1) reduction (reduction.md).

The sawtooth in log Q is removed exactly by using a geometric grid of ratio rho and the
log-density estimator  L(Q) = 4 (S(Q) - S(Q/rho)) / log rho  with rho a power of the
convergent ratio q_{n+2}/q_n (phi^4 resp. (3+2 sqrt2)).  If S(Q) = (L/4) log Q + const +
periodic(log Q) with that period, then L(Q) = L exactly up to the const/periodic residual,
which is O(1/log Q).
"""
import numpy as np

LD = np.longdouble
PHI_LD = (1 + np.sqrt(LD(5))) / 2
SQ2_LD = np.sqrt(LD(2))
PHI = float(PHI_LD)
SQ2 = float(SQ2_LD)


def weights(kind, q):
    q = q.astype(np.int64)
    if kind == 'phi':
        s, c = LD(5) ** LD(0.5), PHI_LD
        qq = 5 * q * q
    else:
        s, c = SQ2_LD, SQ2_LD
        qq = 2 * q * q
    u = np.floor(q.astype(LD) * s).astype(np.int64)
    for _ in range(2):
        u += (qq >= (u + 1) * (u + 1)).astype(np.int64)
        u -= (qq < u * u).astype(np.int64)
    if kind == 'phi':
        p = (q + u) // 2 + 1
        N = (2 * p - q).astype(LD)
        num = N * N - LD(qq)
        d = num / (2 * (N + q.astype(LD) * s))
    else:
        p = u + 1
        PL = p.astype(LD)
        num = PL * PL - LD(qq)
        d = num / (PL + q.astype(LD) * s)
    return 1 / (d * (2 * c * q.astype(LD) + d)) ** 3, d


def conv_above(kind, Qmax):
    """(q,p) with p/q > r, convergents only."""
    if kind == 'phi':
        F = [0, 1]
        while F[-1] <= Qmax:
            F.append(F[-1] + F[-2])
        return [(F[i], F[i + 1]) for i in range(2, len(F) - 1) if i % 2 == 0]
    else:
        q, p = 1, 1
        out = []
        qm, pm = 0, 1          # q_{-1}, p_{-1}
        while q <= Qmax:
            if p * p > 2 * q * q:
                out.append((q, p))
            q, p, qm, pm = 2 * q + qm, 2 * p + pm, q, p
        return out


def scan(kind, Qmax, rho, m, chunk=25_000_000):
    """grid Q_k = round(rho^(k/m)) up to Qmax; returns (grid, S_true, S_all)."""
    nmax = int(np.floor(m * np.log(Qmax) / np.log(rho))) + 1
    grid = np.array(sorted(set(int(round(rho ** (k / m))) for k in range(1, nmax + 1))), dtype=np.int64)
    ng = len(grid)
    acc = np.zeros(ng + 1)
    for q0 in range(1, Qmax + 1, chunk):
        q1 = min(q0 + chunk - 1, Qmax)
        q = np.arange(q0, q1 + 1, dtype=np.int64)
        w, d = weights(kind, q)
        theta = q.astype(LD) / d
        it = np.searchsorted(grid, theta, side='right')
        acc += np.bincount(it, weights=np.asarray(w, dtype=np.float64), minlength=ng + 1)[:ng + 1]
    return grid, np.cumsum(acc)[:ng]


def S_conv(kind, Q, conv):
    rl = PHI_LD if kind == 'phi' else SQ2_LD
    s = LD(0)
    for (q, p) in conv:
        if q <= Q:
            d = LD(p) - LD(q) * rl
            if d > LD(q) / LD(int(Q)):
                s += 1 / (d * (2 * rl * LD(q) + d)) ** 3
    return float(s)


if __name__ == "__main__":
    import sys
    Qmax = int(float(sys.argv[1]))
    out = []
    for kind, rho, r in (('phi', float(PHI_LD) ** 4, PHI), ('sqrt2', (3 + 2 * float(SQ2_LD)) ** 2, SQ2)):
        m = 16
        G, S = scan(kind, Qmax, rho, m)
        Gf = G.astype(np.float64)
        L = 4 * (S[m:] - S[:-m]) / np.log(rho)       # exact-ratio shift by m grid steps
        Qs = G[m:]
        Ts = 0.5 * np.log(2 * r * Qs + 1)
        conv = conv_above(kind, Qmax)
        Sc = np.array([S_conv(kind, int(Q), conv) for Q in G])
        Lc = 4 * (Sc[m:] - Sc[:-m]) / np.log(rho)
        print(f"=== r = {kind}   rho = {rho:.6f}  window = one convergent period, {len(Qs)} grid points")
        print("#      Q        T(Q)        L_full(Q)     2S/T       L_conv(Q)    2Sconv/T  nconv")
        for k in range(0, len(Qs), max(1, len(Qs) // 30)):
            print(f"{int(Qs[k]):12d} {Ts[k]:10.5f} {L[k]:14.9f} {2*S[m+k]/Ts[k]:10.6f} "
                  f"{Lc[k]:13.9f} {2*Sc[m+k]/Ts[k]:10.6f} {sum(1 for c in conv if c[0]<=Qs[k]):4d}")
        # plateau statistics over the last three decades
        sel = Qs >= Qmax / 1000
        Lp = L[sel]
        med = np.median(Lp)
        print(f"# plateau of L_full over Q in [{Qmax//1000},{Qmax}]: median={med:.9f} "
              f"min={Lp.min():.9f} max={Lp.max():.9f}  (n={len(Lp)})")
        Lcp = Lc[sel]
        print(f"# plateau of L_conv:                            median={np.median(Lcp):.9f} "
              f"min={Lcp.min():.9f} max={Lcp.max():.9f}")
