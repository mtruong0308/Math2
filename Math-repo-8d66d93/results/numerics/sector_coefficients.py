"""Sector coefficients of the magnitude-cutoff box sum at r = sqrt(D).

For q(n0,n4) = n4^2 - D n0^2 and Lambda -> infinity, split Z^2 into the two
chambers  |n4| > r|n0|  (q > 0)  and the two halves of the wedge
|n4| < r|n0|  (q < 0).  Writing

    P+ = sum over primitive orbits of q(n) = N > 0 of N^-3,
    P- = sum over primitive orbits of q(n) = N < 0 of |N|^-3,

the near-null ladder contributes, in each sector,

    sum |q|^-3 = 2 zeta(6) P+- / log(eps) * log Lambda + O(1),

so each chamber carries a_eta = 2 zeta(6) P+ / log(eps) and each wedge half
a_eta^- = 2 zeta(6) P- / log(eps).  Hence

    sum_{|n|<=Lambda} q^-3   =  2 (a_eta - a_eta^-) log Lambda + O(1),
    sum_{|n|<=Lambda} |q|^-3  =  2 (a_eta + a_eta^-) log Lambda + O(1).

The two agree iff P+ = P-.  If the fundamental unit of Z[sqrt D] has norm -1,
the map alpha -> eps0 alpha is a bijection {q = N} -> {q = -N} preserving
primitive orbits, so P+ = P- exactly.  Without such a unit they differ; the
table below gives P+/P- for the discriminants of Appendix C.

Method: the box sum is computed exactly from the orbit decomposition,
    sum_{|n|<=Lambda} f(q) = sum over primitive points p, m>=1: m max(p)<=Lambda
                              of f(m^2 q(p)),
which is checked against a brute-force box sum.  orbits() enumerates the
primitive orbits with |q| <= NMAX by scanning n0 and the few n4 with
|n4^2 - D n0^2| <= NMAX, then reducing by the unit.

    python3 sector_coefficients.py            # orbit table + box check
    python3 sector_coefficients.py --box      # also the four-sector box sums
"""
import math
from math import isqrt, gcd, sqrt

Z6 = 1.0173430619844491


def fund_unit(D):
    v = 1
    while True:
        u2 = D * v * v + 1
        u = isqrt(u2)
        if u * u == u2:
            return (u, v)
        v += 1


def neg_pell(D, limit=200000):
    v = 1
    while v < limit:
        u2 = D * v * v - 1
        u = isqrt(u2)
        if u * u == u2:
            return (u, v)
        v += 1
    return None


def _mul(u, v, a, b, D):
    return (u * a + D * v * b, v * a + u * b)


def _canon(n4, n0, D, u, v):
    a, b = n4, n0
    while True:
        a2, b2 = _mul(u, -v, a, b, D)
        if max(abs(a2), abs(b2)) < max(abs(a), abs(b)):
            a, b = a2, b2
        else:
            break
    return (a, b) if (max(abs(a), abs(b)), abs(a), b) <= (max(abs(a), abs(b)), abs(a), -b) else (-a, -b)


def orbits(D, NMAX):
    """primitive orbits of n4^2 - D n0^2 = q with |q| <= NMAX, keyed by a canonical point."""
    u, v = fund_unit(D)
    r = sqrt(D)
    B = int(sqrt(NMAX) * (u + v * r + 1) / (2 * r)) + 20
    seen = {}
    for n0 in range(0, B + 1):
        lo = isqrt(max(0, D * n0 * n0 - NMAX))
        hi = isqrt(D * n0 * n0 + NMAX)
        for n4 in range(max(lo - 1, 0), hi + 2):
            q = n4 * n4 - D * n0 * n0
            if q == 0 or abs(q) > NMAX:
                continue
            if n4 == 0 and n0 == 0:
                continue
            if gcd(abs(n4), n0) != 1:
                continue
            seen.setdefault(_canon(n4, n0, D, u, v), q)
    return seen


def _points(n4, n0, D, u, v, Lam):
    out = [(n4, n0), (-n4, -n0)]
    a, b = n4, n0
    while True:
        a, b = _mul(u, v, a, b, D)
        if max(abs(a), abs(b)) > Lam:
            break
        out += [(a, b), (-a, -b)]
    a, b = n4, n0
    while True:
        a, b = _mul(u, -v, a, b, D)
        if max(abs(a), abs(b)) > Lam:
            break
        out += [(a, b), (-a, -b)]
    return [p for p in out if max(abs(p[0]), abs(p[1])) <= Lam]


def _s6(M):
    if M <= 0:
        return 0.0
    if M < 500:
        return sum(m ** -6 for m in range(1, M + 1))
    return Z6 - (M ** -5 / 5 + M ** -6 / 2 + M ** -7 / 2)


def box_from_orbits(D, Lam, NMAX=250, orb=None):
    u, v = fund_unit(D)
    r = sqrt(D)
    if orb is None:
        orb = orbits(D, NMAX)
    out = {'ch+': 0.0, 'ch-': 0.0, 'wg+': 0.0, 'wg-': 0.0}
    for (n4, n0), q in orb.items():
        w = abs(q) ** -3
        for (a, b) in _points(n4, n0, D, u, v, Lam):
            s = w * _s6(Lam // max(abs(a), abs(b)))
            if abs(a) > r * abs(b):
                out['ch+' if a > 0 else 'ch-'] += s
            else:
                out['wg+' if b > 0 else 'wg-'] += s
    return out


def box_direct(D, Lam, block=400):
    import numpy as np
    r = math.sqrt(D)
    out = {'ch+': 0.0, 'ch-': 0.0, 'wg+': 0.0, 'wg-': 0.0}
    n4 = np.arange(-Lam, Lam + 1, dtype=np.int64)[:, None]
    for lo in range(-Lam, Lam + 1, block):
        n0 = np.arange(lo, min(lo + block, Lam + 1), dtype=np.int64)[None, :]
        Q = n4 * n4 - D * n0 * n0
        m = Q != 0
        a = np.abs(Q).astype(float)
        a[~m] = 1.0
        t = np.where(m, 1.0 / a ** 3, 0.0)
        cham = np.abs(n4) > r * np.abs(n0)
        out['ch+'] += t[cham & (n4 > 0)].sum()
        out['ch-'] += t[cham & (n4 < 0)].sum()
        out['wg+'] += t[~cham & (n0 > 0)].sum()
        out['wg-'] += t[~cham & (n0 < 0)].sum()
    return out


DS = [2, 3, 5, 6, 7, 10, 11, 13, 14, 15, 17, 19, 21, 22, 23, 26, 29, 30,
      31, 33, 34, 35, 37, 38, 39, 41, 42, 43, 46, 47]

if __name__ == '__main__':
    import sys
    print(' D   eps norm  P+            P-            a_eta        a_eta^-      P+/P-')
    for D in DS:
        u, v = fund_unit(D)
        L = math.log(u + v * sqrt(D))
        orb = orbits(D, 250)
        Pp = sum(q ** -3 for q in orb.values() if q > 0)
        Pm = sum(abs(q) ** -3 for q in orb.values() if q < 0)
        apo = 2 * Z6 * Pp / L
        amo = 2 * Z6 * Pm / L
        print(f'{D:3d}  {u*u-D*v*v:+3d}   {Pp:.9f}  {Pm:.9f}  {apo:.9f}  {amo:.9f}  {Pp/Pm:10.3f}')
    if '--box' in sys.argv:
        print('\nfour-sector box sums (orbit method), depletion check against brute force:')
        for D in (2, 3, 5):
            u, v = fund_unit(D)
            for Lam in (3000, 6000):
                o = box_from_orbits(D, Lam)
                b = box_direct(D, Lam)
                print(f'  D={D} Lam={Lam}: orbit ch+={o["ch+"]:.6f} wg+={o["wg+"]:.6f} | '
                      f'brute ch+={b["ch+"]:.6f} wg+={b["wg+"]:.6f}')
