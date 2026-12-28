"""Euler-Maclaurin evaluation of the two infinite sums this certification needs.

(A) Hurwitz zeta  zeta(s, alpha) = sum_{k>=0} (k+alpha)^{-s},  integer s>=2, alpha>0.
(B) The full p-sum   St(c,P) = sum_{p>=P} (p^2-c)^{-3},  c = D q^2 integer, a=sqrt(c), P>a.

Both use Euler-Maclaurin with the periodic-Bernoulli *integral* remainder:
   sum_{p>=M} f(p) = int_M^inf f + f(M)/2 - sum_{j=1..J} (B_2j/(2j)!) f^{(2j-1)}(M) + R_J,
   R_J = (1/(2J+2)!) int_M^inf Btilde_{2J+2}(x) f^{(2J+2)}(x) dx ,
   |R_J| <= (max|Btilde_{2J+2}|/(2J+2)!) * int_M^inf |f^{(2J+2)}| ,
   max|Btilde_{2n}(x)|/(2n)! <= 2 zeta(2n)/(2 pi)^{2n} <= (10/3)/(2 pi)^{2n}.
No sign analysis of f^{(2J+2)} is needed: only the absolute-value bound from the partial
fractions of f.
"""
from fractions import Fraction
from decimal import Decimal
from math import factorial
from ivlib import Iv, PI, log_iv, ONE, ZERO

# ------------------------------------------------------------------ Bernoulli numbers
def _bernoulli(n):
    A = [Fraction(0)] * (n + 1)
    B = [Fraction(0)] * (n + 1)
    for m in range(n + 1):
        A[m] = Fraction(1, m + 1)
        for j in range(m, 0, -1):
            A[j - 1] = j * (A[j - 1] - A[j])
        B[m] = A[0]
    return B


BERN = _bernoulli(80)
ZETA_FACTOR = Fraction(10, 3)          # >= 2 zeta(2n) for every n >= 1


def btilde_factor(n):
    """Iv upper bound of max_x |Btilde_{2n}(x)|/(2n)!   (n>=1)."""
    assert n >= 1
    return (Iv.of_frac_bounds(ZETA_FACTOR, ZETA_FACTOR) / (PI * Iv.pt(2)).powi(2 * n))


# ------------------------------------------------------------------ (A) Hurwitz zeta
def hz(s, alpha, M=10, Jmax=26, target=Decimal('1e-58')):
    val = ZERO
    for k in range(M):
        val = val + ONE / (Iv.pt(k) + alpha).powi(s)
    t = Iv.pt(M) + alpha
    val = val + ONE / ((Iv.pt(s) - ONE) * t.powi(s - 1)) + (ONE / Iv.pt(2)) / t.powi(s)
    best = (val.rad() + Decimal('1e30'), val)
    for j in range(1, Jmax + 1):
        coef = Fraction(BERN[2 * j], factorial(2 * j))
        poch = Fraction(factorial(s + 2 * j - 2), factorial(s - 1))
        val = val + Iv.of_frac_bounds(coef * poch, coef * poch) / t.powi(s + 2 * j - 1)
        n = j + 1
        poch2 = Fraction(factorial(s + 2 * n - 1), factorial(s - 1))
        rem = (btilde_factor(n) * Iv.of_frac_bounds(poch2, poch2) /
               (Iv.pt(s + 2 * n - 1) * t.powi(s + 2 * n - 1))).absmax()
        cand = val + Iv(-rem, rem)
        if cand.rad() < best[0]:
            best = (cand.rad(), cand)
        if rem < target:
            return cand
    return best[1]


# ------------------------------------------------------------------ (B) quadratic p-sum
def quad_pf(m, a):
    """partial-fraction coefficient A_m of 1/((x-a)^3 (x+a)^3); B_m = (-1)^m A_m."""
    if m == 1:
        return Iv.pt(3) / (Iv.pt(16) * a.powi(5))
    if m == 2:
        return -Iv.pt(3) / (Iv.pt(16) * a.powi(4))
    return ONE / (Iv.pt(8) * a.powi(3))


def _dcoef(m, k):
    return Fraction(factorial(m + k - 1), factorial(m - 1))


def quad_df(k, M, a):
    """f^{(k)}(M) for f(x)=(x^2-a^2)^{-3}, from partial fractions."""
    s = ZERO
    d1 = Iv.pt(M) - a
    d2 = Iv.pt(M) + a
    for m in (1, 2, 3):
        A = quad_pf(m, a)
        Bm = A if m % 2 == 0 else -A
        cf = Iv.of_frac_bounds(_dcoef(m, k), _dcoef(m, k))
        s = s + (A / d1.powi(m + k) + Bm / d2.powi(m + k)) * cf
    return -s if k % 2 else s


def quad_dbound(k, M, a):
    """Upper bound of int_M^inf |f^{(k)}| dx (k = 2J+2)."""
    tot = ZERO
    d1 = Iv.pt(M) - a
    d2 = Iv.pt(M) + a
    for m in (1, 2, 3):
        am = Fraction(quad_pf(m, a).absmax())
        cf = Iv.of_frac_bounds(_dcoef(m, k) * am, _dcoef(m, k) * am)
        tot = tot + cf / (Iv.pt(m + k - 1) * d1.powi(m + k - 1))
        tot = tot + cf / (Iv.pt(m + k - 1) * d2.powi(m + k - 1))
    return tot


def quad_integral(M, a):
    """int_M^inf (x^2-a^2)^{-3} dx, M>a>0."""
    Miv = Iv.pt(M)
    d = Miv * Miv - a * a
    t1 = Miv / (Iv.pt(4) * a.powi(2) * d.powi(2))
    t2 = -(Iv.pt(3) * Miv) / (Iv.pt(8) * a.powi(4) * d)
    t3 = (Iv.pt(3) / (Iv.pt(16) * a.powi(5))) * log_iv((Miv + a) / (Miv - a))
    return t1 + t2 + t3


def quad_scaled_exact(P, M, c, scale):
    """(lo,hi) integers with lo/scale <= sum_{P<=p<M}(p^2-c)^{-3} <= hi/scale (exact ints)."""
    lo = 0; hi = 0
    for p in range(P, M):
        n = p * p - c
        n3 = n * n * n
        lo += scale // n3
        hi += -((-scale) // n3)
    return lo, hi


def quad_sum(c, P, a, scale, Jmax=26, target=Decimal('1e-55')):
    """Iv enclosure of sum_{p>=P}(p^2-c)^{-3}, c=D q^2, a=sqrt(c), P>a."""
    overall = None
    for K in range(0, 4000):
        M = P + K
        lo, hi = quad_scaled_exact(P, M, c, scale)
        base = Iv.of_frac_bounds(Fraction(lo, scale), Fraction(hi, scale))
        val = base + quad_integral(M, a) + quad_df(0, M, a) / Iv.pt(2)
        best = (val.rad() + Decimal('1e30'), val)
        for j in range(1, Jmax + 1):
            coef = Fraction(BERN[2 * j], factorial(2 * j))
            val = val - quad_df(2 * j - 1, M, a) * Iv.of_frac_bounds(coef, coef)
            n = j + 1
            rem = (btilde_factor(n) * quad_dbound(2 * n, M, a)).absmax()
            cand = val + Iv(-rem, rem)
            if cand.rad() < best[0]:
                best = (cand.rad(), cand)
            if rem < target:
                return cand
        if overall is None or best[0] < overall[0]:
            overall = best
        if overall[0] < target:
            return overall[1]
    return overall[1]


# ------------------------------------------------------------------ fast quadratic EM
from ivlib import _F, _C, PREC, log_iv_fast

_CJ = {}
_POCH = {}


def coef_frac(j):
    r = _CJ.get(j)
    if r is None:
        r = Fraction(BERN[2 * j], factorial(2 * j))
        _CJ[j] = r
    return r


def poch(m, k):
    r = _POCH.get((m, k))
    if r is None:
        r = Fraction(factorial(m + k - 1), factorial(m - 1))
        _POCH[(m, k)] = r
    return r


_BF = {}


def bf_cache(n):
    r = _BF.get(n)
    if r is None:
        r = btilde_factor(n).hi
        _BF[n] = r
    return r


def St_EM_fast(D, q, sqrtD, scale, uv, Jmax=18, target=Decimal('1e-26')):
    """Rigorous Iv enclosure of sum_{p>=P(q)} (p^2-D q^2)^{-3}, P(q)=ceil(uq/v).

    Euler-Maclaurin from M:  sum_{p>=M} f = int_M^inf f + f(M)/2
        - sum_{j=1..J} (B_2j/(2j)!) f^{(2j-1)}(M) + R_J,
        |R_J| <= (max|Btilde_{2J+2}|/(2J+2)!) * int_M^inf |f^{(2J+2)}|,
    f(x)=(x^2-a^2)^{-3}=sum_{m=1..3} A_m (x-a)^{-m} + B_m (x+a)^{-m},
    A_1=3/(16a^5), A_2=-3/(16a^4), A_3=1/(8a^3), B_m=(-1)^m A_m.
    """
    u, v = uv
    P = -((-u * q) // v)
    a = sqrtD * Iv.pt(q)
    c = D * q * q
    amd = float(a.mid()) if a.mid() > 0 else 1.0
    rho = max(4, int(200.0 / amd) + 1)
    best = None
    lo = 0; hi = 0; pcur = P
    while rho <= 16384:
        M = max(P, int(a.hi) + rho + 1)
        for p in range(pcur, M):
            n = p * p - c
            n3 = n * n * n
            lo += scale // n3
            hi += -((-scale) // n3)
        pcur = max(pcur, M)
        a2 = a * a; a3 = a2 * a; a4 = a2 * a2; a5 = a4 * a
        A1 = Iv.rat(3, 16) / a5
        A2 = -Iv.rat(3, 16) / a4
        A3 = Iv.rat(1, 8) / a3
        Am = (None, A1, A2, A3)
        amf = (None,) + tuple(Fraction(Am[m].absmax()) for m in (1, 2, 3))
        Miv = Iv.pt(M)
        x1 = ONE / (Miv - a); x2 = ONE / (Miv + a)
        u1 = x1 * x1; u2 = x2 * x2
        x1p = [None, x1, x1 * x1, x1 * x1 * x1, x1 * x1 * x1 * x1]
        x2p = [None, x2, x2 * x2, x2 * x2 * x2, x2 * x2 * x2 * x2]
        P1 = [None] + [Am[m] * x1p[m + 1] for m in (1, 2, 3)]
        P2 = [None] + [(Am[m] if m % 2 == 0 else -Am[m]) * x2p[m + 1] for m in (1, 2, 3)]
        d = Miv * Miv - a2
        val = Iv.of_frac_bounds(Fraction(lo, scale), Fraction(hi, scale))
        val = val + (Miv / (Iv.pt(4) * a2 * d * d))
        val = val - (Iv.pt(3) * Miv) / (Iv.pt(8) * a4 * d)
        val = val + (Iv.pt(3) / (Iv.pt(16) * a5)) * log_iv_fast((Miv + a) / (Miv - a))
        val = val + (ONE / d.powi(3)) * Iv.rat(1, 2)
        v1 = [None] + [P1[m] for m in (1, 2, 3)]
        v2 = [None] + [P2[m] for m in (1, 2, 3)]
        for j in range(1, Jmax + 1):
            if j > 1:
                v1 = [None] + [v1[m] * u1 for m in (1, 2, 3)]
                v2 = [None] + [v2[m] * u2 for m in (1, 2, 3)]
            s = ZERO
            for m in (1, 2, 3):
                s = s + (v1[m] + v2[m]) * Iv.pt(poch(m, 2 * j - 1).numerator)
            cf2 = coef_frac(j)
            if cf2:
                val = val + s * Iv.of_frac_bounds(cf2, cf2)
            n = j + 1
            k = 2 * n
            bf = bf_cache(n)
            tot = Decimal(0)
            for m in (1, 2, 3):
                cfc = poch(m, k) * amf[m]
                fq = _C.divide(Decimal(cfc.numerator), Decimal(cfc.denominator))
                fq = _C.divide(fq, Decimal(m + k - 1))
                pw1 = _C.multiply(x1p[m].hi, _C.power(u1.hi, n - 1))
                pw2 = _C.multiply(x2p[m].hi, _C.power(u2.hi, n - 1))
                tot = _C.add(tot, _C.add(_C.multiply(fq, pw1), _C.multiply(fq, pw2)))
            rem = _C.multiply(bf, tot)
            cand = val + Iv(-rem, rem)
            if best is None or cand.rad() < best[0]:
                best = (cand.rad(), cand)
            if rem < target:
                return cand
        rho *= 2
    return best[1]
