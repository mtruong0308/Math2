"""Shared exact-arithmetic utilities for the cone-restricted indefinite KK sums.

Conventions
-----------
r > 1 is a real quadratic irrational with conjugate r' < r.
Q(p,q) = p^2 - (r+r') p q + r r' q^2 = (p - r q)(p - r' q)   (integral on Z^2)
q_mod(p,q) = p^2 - r^2 q^2 = (p-rq)(p+rq)                     (the model form)
Chamber C = {q >= 1, p > r q};  rapidity eta = artanh(r q / p), so
    e^{2 eta} = (p + r q)/(p - r q),   0 < eta < infinity.
D = {q >= 1, p >= (u/v) q} is the fundamental domain for the action of
M = [[u, -c r r'], [c, d]] (with eps = d + c r = u + v r totally positive unit).
"""
import math
import numpy as np
import mpmath as mp

mp.mp.dps = 50

SQ5 = mp.sqrt(5)
PHI = (1 + SQ5) / 2
PSI = (1 - SQ5) / 2
LOGPHI = mp.log(PHI)
ZETA3 = mp.zeta(3)
ZETA6 = mp.zeta(6)

# L(3, chi_5) via Hurwitz zeta
_chi5 = lambda n: (0 if n % 5 == 0 else (1 if n % 5 in (1, 4) else -1))
LCHI5 = mp.mpf(5) ** -3 * (mp.zeta(3, mp.mpf(1)/5) - mp.zeta(3, mp.mpf(2)/5)
                           - mp.zeta(3, mp.mpf(3)/5) + mp.zeta(3, mp.mpf(4)/5))
ZETA3L5 = ZETA3 * LCHI5                      # zeta(3) L(3, chi_5) = 1.0275480117...
AMP_PHI = (2 * PHI / SQ5) ** -3              # 5 sqrt5 / (8 phi^3) = 0.3299150281...
W_PHI = AMP_PHI * ZETA3L5                    # Sigma_* = 0.3390035311938...
AETA_PHI = W_PHI / LOGPHI                    # 0.7044788044263...
BARE_PHI = 4 * AMP_PHI / LOGPHI              # 5 sqrt5/(2 phi^3 log phi) = 2.7423684202...


def pell_unit(D):
    """Least solution u^2 - D v^2 = 1 (u,v>0) for squarefree D>1."""
    a0 = math.isqrt(D)
    m, d, a = 0, 1, a0
    p0, p1, q0, q1 = 0, 1, 1, 0
    while True:
        p = a * p1 + p0
        q = a * q1 + q0
        p0, p1, q0, q1 = p1, p, q1, q
        if p * p - D * q * q == 1:
            return p, q
        m = d * a - m
        d = (D - m * m) // d
        a = (a0 + m) // d


def kronecker(a, n):
    """Kronecker symbol (a/n), n > 0 (or n<0 with sign convention)."""
    if n == 0:
        return 1 if a in (1, -1) else 0
    res = 1
    if n < 0:
        n = -n
        if a < 0:
            res = -res
    while n % 2 == 0:
        n //= 2
        if a % 2 == 0:
            return 0
        if a % 8 in (3, 5):
            res = -res
    a %= n
    while a != 0:
        while a % 2 == 0:
            a //= 2
            if n % 8 in (3, 5):
                res = -res
        a, n = n, a
        if a % 4 == 3 and n % 4 == 3:
            res = -res
        a %= n
    return res if n == 1 else 0


def L_dirichlet(disc, mod, s=3):
    """L(s, chi_disc) = mod^{-s} sum_a chi_disc(a) zeta(s, a/mod)."""
    tot = mp.mpf(0)
    for a in range(1, mod + 1):
        c = kronecker(disc, a)
        if c:
            tot += c * mp.zeta(s, mp.mpf(a) / mod)
    return tot / mp.mpf(mod) ** s


def delta_phi_array(q):
    """delta_q = ceil(q phi) - q phi for int64 array q, computed from exact integers."""
    q = np.asarray(q, dtype=np.int64)
    qq5 = 5 * q * q
    PHI_LD = (1 + np.sqrt(np.longdouble(5))) / 2
    u = np.floor(q.astype(np.longdouble) * np.sqrt(np.longdouble(5))).astype(np.int64)
    for _ in range(2):
        u += (qq5 >= (u + 1) * (u + 1)).astype(np.int64)
        u -= (qq5 < u * u).astype(np.int64)
    p = (q + u) // 2 + 1
    N = 2 * p - q
    NL = N.astype(np.longdouble)
    QL = q.astype(np.longdouble)
    num = NL * NL - qq5.astype(np.longdouble)
    d = num / (2 * (NL + QL * np.sqrt(np.longdouble(5))))
    return d, p, PHI_LD


def delta_sqrtD_array(q, D):
    """delta_q = ceil(q sqrt D) - q sqrt D for int64 array q."""
    q = np.asarray(q, dtype=np.int64)
    qqD = D * q * q
    sD = np.sqrt(np.longdouble(D))
    u = np.floor(q.astype(np.longdouble) * sD).astype(np.int64)
    for _ in range(2):
        u += (qqD >= (u + 1) * (u + 1)).astype(np.int64)
        u -= (qqD < u * u).astype(np.int64)
    p = u + 1
    num = (p.astype(np.longdouble) ** 2 - qqD.astype(np.longdouble))
    d = num / (p.astype(np.longdouble) + q.astype(np.longdouble) * sD)
    return d, p, sD
