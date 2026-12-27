"""Denominator-collapse certification of  a_eta(sqrt D) = (2 zeta(6)/log eps_D) * P_D(3).

P_D(3) = sum over <eps_D>-orbits of (p^2-Dq^2)^{-3}, each orbit contributing its unique
REDUCED primitive representative (p/q >= u/v, gcd(p,q)=1).

PRIMARY (certified) route -- one closed-form term per denominator q:
    P = sum_{q>=1} S(q),   S(q) = sum_{p >= P(q), gcd(p,q)=1} (p^2-Dq^2)^{-3},
    P(q) = ceil(u q / v),
    S(q) = sum_{e|q} mu(e) e^{-6} St(q/e)        (Moebius over the condition gcd(p,q)=1),
    St(q) = sum_{p>=P(q)} (p^2-Dq^2)^{-3}        -- the FULL infinite p-sum, closed form
                                                  via Euler-Maclaurin (hub.St_EM_fast),
    P in [ sum_{q<=Q} S(q) ,  sum_{q<=Q} S(q) + v^6 Q^{-5}/5 + v^4 Q^{-4}/(16 sqrt D) ].
There is no p-truncation at all; only the q-sum is cut, with a proved bound.

SECONDARY (independent) route: direct integer enumeration of reduced primitive pairs with
N = p^2-Dq^2 <= X, exact fixed-point integer summation, plus a tail bound.  Used for the
C1 tail checks and to cross-check the primary route.
"""
import sys, json, time
from fractions import Fraction
from decimal import Decimal
from math import isqrt, gcd, factorial
from ivlib import Iv, PI, ZERO, ONE, zeta6_iv, log_iv, log_iv_fast, sqrt_int, _F, _C
from hub import hz, St_EM_fast, btilde_factor

SCALE = 10 ** 60


# ------------------------------------------------------------------ Pell unit
def fund(D):
    a0 = isqrt(D)
    assert a0 * a0 != D
    m, d, a = 0, 1, a0
    H = [1, a0]; K = [0, 1]
    while True:
        m = d * a - m; d = (D - m * m) // d; a = (a0 + m) // d
        h = a * H[-1] + H[-2]; k = a * K[-1] + K[-2]
        H.append(h); K.append(k)
        if h * h - D * k * k == 1:
            return h, k


# ------------------------------------------------------------------ direct enumeration
def direct_sum(D, u, v, X, scale=SCALE):
    """Iv enclosure of sum over reduced primitive pairs with N=p^2-Dq^2 <= X of N^{-3},
    exact integer fixed point; also returns the number of pairs."""
    lo = 0; hi = 0; cnt = 0
    qmax = isqrt(v * v * X) + 2
    for q in range(1, qmax + 1):
        P = -((-u * q) // v)
        Pend = isqrt(X + D * q * q)
        for p in range(P, Pend + 1):
            if gcd(p, q) == 1:
                n = p * p - D * q * q
                if 0 < n <= X:
                    n3 = n * n * n
                    lo += scale // n3
                    hi += -((-scale) // n3)
                    cnt += 1
    return Iv.of_frac_bounds(Fraction(lo, scale), Fraction(hi, scale)), cnt


def tally_outer_q(D, u, v, X):
    tally = {}
    qmax = isqrt(v * v * X) + 2
    for q in range(1, qmax + 1):
        P = -((-u * q) // v)
        for p in range(P, isqrt(X + D * q * q) + 1):
            if gcd(p, q) == 1:
                n = p * p - D * q * q
                if 0 < n <= X:
                    tally[n] = tally.get(n, 0) + 1
    return tally


def tally_outer_n(D, u, v, X):
    """Independent code path: for each norm value n and each q, test whether n+Dq^2 is a
    perfect square with p v >= q u and gcd(p,q)=1."""
    tally = {}
    qmax = isqrt(v * v * X) + 2
    for n in range(1, X + 1):
        for q in range(1, qmax + 1):
            m = n + D * q * q
            p = isqrt(m)
            if p * p == m and p * v >= q * u and gcd(p, q) == 1:
                tally[n] = tally.get(n, 0) + 1
    return tally


# ------------------------------------------------------------------ Moebius
_MU = {}


def mobius_value(n):
    r = _MU.get(n)
    if r is not None:
        return r
    m = n; cnt = 0; p = 2
    while p * p <= m:
        if m % p == 0:
            m //= p
            if m % p == 0:
                _MU[n] = 0
                return 0
            cnt += 1
        p += 1
    if m > 1:
        cnt += 1
    r = -1 if cnt % 2 else 1
    _MU[n] = r
    return r


def divisors(n):
    ds = []
    i = 1
    while i * i <= n:
        if n % i == 0:
            ds.append(i)
            if i != n // i:
                ds.append(n // i)
        i += 1
    return ds


# ------------------------------------------------------------------ primary route
def primary(D, Q, sqrtD, scale=SCALE, target=Decimal('1e-25'), verbose=False):
    """Returns (P_interval, sum_{q<=Q} S(q) interval, tail bound interval)."""
    u, v = fund(D)
    t0 = time.time()
    St = [None] * (Q + 1)
    for q in range(1, Q + 1):
        St[q] = St_EM_fast(D, q, sqrtD, scale, (u, v), target=target)
        if verbose and q % 500 == 0:
            print('   q=%d %.1fs' % (q, time.time() - t0), flush=True)
    tot = ZERO
    for q in range(1, Q + 1):
        s = ZERO
        for e in divisors(q):
            mu = mobius_value(e)
            if mu:
                w = Fraction(mu, e ** 6)
                s = s + St[q // e] * Iv.of_frac_bounds(w, w)
        tot = tot + s
    tb = tail_bound(D, u, v, Q)
    return Iv(tot.lo, _C.add(tot.hi, tb.hi)), tot, tb


def tail_bound(D, u, v, Q):
    """Tail(Q) = sum_{q>Q} S(q) <= v^6 Q^{-5}/5 + v^4 Q^{-4}/(16 sqrt D)."""
    sd = sqrt_int(D)
    t1 = Iv.pt(v ** 6) * Iv.rat(1, 5) * (ONE / Iv.pt(Q).powi(5))
    t2 = Iv.pt(v ** 4) * (ONE / Iv.pt(16)) * (ONE / sd) * (ONE / Iv.pt(Q).powi(4))
    return t1 + t2


# ------------------------------------------------------------------ bounds for C1
def claim_standard(v, X):
    """v * ( (2/3) X^{-3/2} + X^{-5/2} ): the classical bound from N >= q^2/v^2."""
    sx = sqrt_int(X)
    return Iv.pt(v) * (Iv.rat(2, 3) * (ONE / (Iv.pt(X) * sx)) + ONE / (sx * Iv.pt(X).powi(2)))


def claim_sharp(D, v, X):
    """Q2 X^{-3} + (X^{-2}/(4 sqrt D))(1+ln Q2) + v^6 Q2^{-5}/5 + v^4 Q2^{-4}/(16 sqrt D),
    Q2 = isqrt(v^2 X)+1  (the sharper bound proved in report.md)."""
    sd = sqrt_int(D)
    Q2 = isqrt(v * v * X) + 1
    t1 = Iv.pt(Q2) / Iv.pt(X).powi(3)
    t2 = (ONE / Iv.pt(X).powi(2)) / (Iv.pt(4) * sd) * (ONE + log_iv_fast(Iv.pt(Q2)))
    t3 = Iv.pt(v ** 6) * Iv.rat(1, 5) / Iv.pt(Q2).powi(5)
    t4 = Iv.pt(v ** 4) / (Iv.pt(16) * sd) / Iv.pt(Q2).powi(4)
    return t1 + t2 + t3 + t4


# ------------------------------------------------------------------ assembly
def a_eta(D, Piv):
    """(2 zeta(6)/log eps_D) * P, rigorously."""
    u, v = fund(D)
    eps = Iv.pt(u) + Iv.pt(v) * sqrt_int(D)
    L = log_iv_fast(eps)
    z6 = zeta6_iv()
    return (Iv.pt(2) * z6 / L) * Piv, L, z6
