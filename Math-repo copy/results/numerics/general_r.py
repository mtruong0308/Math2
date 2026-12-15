"""Non-quadratic r: e = [2;1,2,1,1,4,1,1,6,1,1,8,...] (and cbrt2).

Computes S_true(Q) = sum_{q<=Q} W_q 1{delta_q > q/Q}, W_q = (delta_q(2rq+delta_q))^{-3},
delta_q = ceil(q r) - q r, on a log grid; hence
    Phi_r(T)/T  =  2 S_true(Q)/T(Q) + O(1/T),     T(Q) = (1/2) log(2 r Q + 1).

delta is evaluated in long double (absolute error ~1e-11 for q<=1e9); the few q with
delta < 1e-6 are recomputed with mpmath (30 digits).  Those carry the large weights, so the
remaining relative error in every retained weight is < 1e-4, and the total mass of the
discarded-precision terms is O(1).
"""
import numpy as np
import mpmath as mpm
from math import floor

mpm.mp.dps = 40
LD = np.longdouble


def cf_e(N):
    """partial quotients of e"""
    a = [2]
    k = 1
    while len(a) < N:
        a += [1, 2 * k, 1]
        k += 1
    return a[:N]


def convergents(a):
    pm, p = 1, a[0]
    qm, q = 0, 1
    out = [(p, q)]
    for ai in a[1:]:
        pm, p = p, ai * p + pm
        qm, q = q, ai * q + qm
        out.append((p, q))
    return out


def prep(a, Qmax):
    conv = convergents(a)
    for (p, q) in conv:
        if q > 100 * Qmax:
            return p, q, conv
    return conv[-1][0], conv[-1][1], conv


def weights_general(q, r_ld, r_mp, Qmax):
    q = q.astype(np.int64)
    x = q.astype(LD) * r_ld
    f = x - np.floor(x)
    f = np.asarray(f, dtype=np.float64)
    d = 1.0 - f                       # delta = ceil(qr) - qr
    # refine the near-null ones with mpmath
    bad = np.where(f > 1 - 1e-6)[0]
    if len(bad):
        db = np.empty(len(bad))
        for j, i in enumerate(bad):
            qq = int(q[i])
            y = mpm.mpf(qq) * r_mp
            fr = y - mpm.floor(y)
            db[j] = float(1 - fr)
        d[bad] = db
    d = d.astype(LD)
    return 1 / (d * (2 * r_ld * q.astype(LD) + d)) ** 3, d


def scan_general(a, Qmax, ng=60, chunk=25_000_000):
    p, q, conv = prep(a, Qmax)
    r_mp = mpm.mpf(p) / q
    r_ld = LD(p) / LD(q)
    grid = sorted(set(int(round(10 ** (k / ng * np.log10(Qmax)))) for k in range(1, ng + 1)))
    grid = np.array(grid, dtype=np.int64)
    acc = np.zeros(len(grid) + 1)
    for q0 in range(1, Qmax + 1, chunk):
        q1 = min(q0 + chunk - 1, Qmax)
        qq = np.arange(q0, q1 + 1, dtype=np.int64)
        w, d = weights_general(qq, r_ld, r_mp, Qmax)
        theta = qq.astype(LD) / d
        it = np.searchsorted(grid, theta, side='right')
        acc += np.bincount(it, weights=np.asarray(w, dtype=np.float64), minlength=len(grid) + 1)[:len(grid) + 1]
    S = np.cumsum(acc)[:len(grid)]
    return grid, S, conv, float(r_ld)


def predict(a, T, r):
    """sum_{n<=N(T)} a_{n+1}^3, N(T) = max{n : a_{n+1} q_n^2 <= e^{2T}/r}"""
    conv = convergents(a)
    E = mpm.e ** (2 * mpm.mpf(T))
    N = -1
    for n in range(len(a) - 1):
        q = conv[n][1]
        if a[n + 1] * q * q <= E / r:
            N = n
        else:
            break
    return N, sum(a[n + 1] ** 3 for n in range(N + 1))


if __name__ == "__main__":
    import sys
    which = sys.argv[1]
    Qmax = int(float(sys.argv[2]))
    if which == 'e':
        a = cf_e(120)
    else:
        # cbrt2: partial quotients from high precision
        x = mpm.mpf(2) ** (mpm.mpf(1) / 3)
        a = []
        for _ in range(120):
            ai = int(mpm.floor(x))
            a.append(ai)
            x = 1 / (x - ai)
    G, S, conv, r = scan_general(a, Qmax)
    print(f"# r = {which} = {r:.15f}   Qmax={Qmax}")
    print("#      Q          T(Q)        S_true(Q)     2S/T      Phi_pred/T   N   sum a^3")
    for k in range(len(G)):
        Q = int(G[k])
        T = 0.5 * float(np.log(2 * r * Q + 1))
        N, Sa = predict(a, T, r)
        print(f"{Q:12d} {T:10.5f} {S[k]:13.7f} {2*S[k]/T:12.6f} {Sa/T:12.6f} {N:4d} {Sa:10.1f}")
