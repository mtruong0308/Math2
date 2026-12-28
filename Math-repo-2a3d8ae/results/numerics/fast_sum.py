"""Fast evaluation of S(Q) = sum_{q<=Q} W_q, W_q = (delta_q(2 r q + delta_q))^{-3},
delta_q = ceil(q r) - q r, for r = phi and r = sqrt2, in exact-integer-based long double.

Uses: 2*delta_q = N - q*sqrt5 (phi)  with N = 2*ceil(q phi) - q,
      delta_q = (N^2-5q^2)/(2(N+q sqrt5))   [exact integer numerator],
and analogously delta_q = (p^2-2q^2)/(p+q sqrt2) for sqrt2.
All integers involved are < 2^64 for q <= 1.3e9, so numpy longdouble holds them exactly.
"""
import numpy as np

LD = np.longdouble
SQ5 = LD(5) ** LD(0.5)
SQ2 = LD(2) ** LD(0.5)
PHI = (1 + SQ5) / 2


def weights_phi(q):
    q = q.astype(np.int64)
    qq5 = 5 * q * q                       # <= 5*1.69e18 fits int64 for q<=1.3e9
    u = np.floor(q.astype(LD) * SQ5).astype(np.int64)
    for _ in range(2):                    # exact correction of the floor
        u += (qq5 >= (u + 1) * (u + 1)).astype(np.int64)
        u -= (qq5 < u * u).astype(np.int64)
    p = (q + u) // 2 + 1
    N = 2 * p - q
    NL = N.astype(LD)
    QL = q.astype(LD)
    num = NL * NL - LD(qq5)               # exact
    d = num / (2 * (NL + QL * SQ5))
    return 1 / (d * (2 * PHI * QL + d)) ** 3, d


def weights_sqrt2(q):
    q = q.astype(np.int64)
    qq2 = 2 * q * q
    u = np.floor(q.astype(LD) * SQ2).astype(np.int64)
    for _ in range(2):
        u += (qq2 >= (u + 1) * (u + 1)).astype(np.int64)
        u -= (qq2 < u * u).astype(np.int64)
    p = u + 1
    PL = p.astype(LD)
    QL = q.astype(LD)
    num = PL * PL - LD(qq2)
    d = num / (PL + QL * SQ2)
    return 1 / (d * (2 * SQ2 * QL + d)) ** 3, d


def scan(kind, Qmax, grid, chunk=20_000_000):
    """returns dict Q -> (S(Q), S_nearnull(Q)) where S_nearnull keeps only near-null exponents
    (delta_q < q/Q, i.e. the terms the cutoff at T=(1/2)log(2rQ) removes)."""
    fn = weights_phi if kind == 'phi' else weights_sqrt2
    grid = sorted(grid)
    out = {}
    tot = LD(0)
    gi = 0
    for q0 in range(1, Qmax + 1, chunk):
        q1 = min(q0 + chunk - 1, Qmax)
        q = np.arange(q0, q1 + 1, dtype=np.int64)
        w, d = fn(q)
        cw = np.cumsum(w.astype(LD))
        while gi < len(grid) and grid[gi] <= q1:
            j = grid[gi] - q0
            out[grid[gi]] = tot + cw[j]
            gi += 1
        tot += cw[-1]
    return out


if __name__ == "__main__":
    import sys
    kind = sys.argv[1]
    Qmax = int(float(sys.argv[2]))
    ng = int(sys.argv[3]) if len(sys.argv) > 3 else 40
    grid = [int(round(10 ** (k / ng * np.log10(Qmax)))) for k in range(1, ng + 1)]
    grid = sorted(set(grid))
    res = scan(kind, Qmax, grid)
    r = float(PHI) if kind == 'phi' else float(np.sqrt(2.0))
    print(f"# r={kind}  Qmax={Qmax}")
    print("#     Q          S(Q)           4S/log(2rQ)     4S/log(Q)      #conv")
    conv = []
    a, b = 1, 1
    if kind == 'phi':
        conv = [1, 2]
        a, b = 1, 2
        while b <= Qmax:
            a, b = b, a + b
            conv.append(b)
    else:
        conv = [1, 2]
        a, b = 2, 5
        while b <= Qmax:            # pell: q_n = 1,2,5,12,29,...
            a, b = b, 2 * b + a
            conv.append(b)
    for Q in grid:
        S = res[Q]
        print(f"{Q:12d}  {float(S):.10f}  {float(4*S/LD(np.log(2*r*Q))):.8f}  "
              f"{float(4*S/LD(np.log(Q))):.8f}   {sum(1 for c in conv if c <= Q)}")
