"""Rigorous interval arithmetic: `decimal` with directed rounding, plus exact-rational
series for the constants (Machin pi, atanh log, zeta(6)).

No float64 anywhere in the certified path.
"""
from decimal import Decimal, Context, ROUND_FLOOR, ROUND_CEILING
from fractions import Fraction
from math import isqrt

PREC = 45
_F = Context(prec=PREC, rounding=ROUND_FLOOR, Emax=10**6, Emin=-10**6)
_C = Context(prec=PREC, rounding=ROUND_CEILING, Emax=10**6, Emin=-10**6)

TINY = Decimal(10) ** (-(PREC - 8))


def _dec(x):
    return x if isinstance(x, Decimal) else Decimal(x)


class Iv:
    __slots__ = ('lo', 'hi')

    def __init__(self, lo, hi=None):
        self.lo = _dec(lo)
        self.hi = self.lo if hi is None else _dec(hi)
        assert self.lo <= self.hi, (self.lo, self.hi)

    @staticmethod
    def pt(x):
        return Iv(_dec(x))

    @staticmethod
    def rat(p, q):
        p = Decimal(p); q = Decimal(q)
        return Iv(_F.divide(p, q), _C.divide(p, q))

    @staticmethod
    def of_frac_bounds(flo, fhi):
        return Iv(_F.divide(Decimal(flo.numerator), Decimal(flo.denominator)),
                  _C.divide(Decimal(fhi.numerator), Decimal(fhi.denominator)))

    def __add__(s, t):
        return Iv(_F.add(s.lo, t.lo), _C.add(s.hi, t.hi))

    def __neg__(s):
        return Iv(-s.hi, -s.lo)

    def __sub__(s, t):
        return Iv(_F.subtract(s.lo, t.hi), _C.subtract(s.hi, t.lo))

    def __mul__(s, t):
        lo = min(_F.multiply(a, b) for a in (s.lo, s.hi) for b in (t.lo, t.hi))
        hi = max(_C.multiply(a, b) for a in (s.lo, s.hi) for b in (t.lo, t.hi))
        return Iv(lo, hi)

    def __truediv__(s, t):
        assert not (t.lo <= 0 <= t.hi), 'division by interval containing 0'
        lo = min(_F.divide(a, b) for a in (s.lo, s.hi) for b in (t.lo, t.hi))
        hi = max(_C.divide(a, b) for a in (s.lo, s.hi) for b in (t.lo, t.hi))
        return Iv(lo, hi)

    def scale(s, k):
        k = Decimal(k)
        return Iv(_F.multiply(s.lo, k), _C.multiply(s.hi, k))

    def absmax(s):
        return max(abs(s.lo), abs(s.hi))

    def sqrt(s):
        assert s.lo >= 0
        return Iv(_F.sqrt(s.lo), _C.sqrt(s.hi))

    def powi(s, n):
        r = Iv.pt(1)
        for _ in range(n):
            r = r * s
        return r

    def inv(s):
        return Iv.pt(1) / s

    def mid(s):
        return _C.divide(_F.add(s.lo, s.hi), Decimal(2))

    def rad(s):
        return _C.divide(_C.subtract(s.hi, s.lo), Decimal(2))

    def __repr__(s):
        return 'Iv[%s, %s]' % (s.lo, s.hi)


ZERO = Iv.pt(0)
ONE = Iv.pt(1)


# ---------------------------------------------------------------- constants (exact rationals)
def _atan_inv_frac(m, digits=PREC + 15):
    """atan(1/m), m>=2 integer, as a (lo,hi) pair of Fractions (alternating series,
    |remainder| <= first omitted term)."""
    eps = Fraction(1, 10 ** digits)
    total = Fraction(0)
    k = 0
    while True:
        term = Fraction(1, (2 * k + 1) * m ** (2 * k + 1))
        total += term if k % 2 == 0 else -term
        if term < eps:
            return (total - term, total + term)
        k += 1


def _pi_frac(digits=PREC + 15):
    a = _atan_inv_frac(5, digits); b = _atan_inv_frac(239, digits)
    return (16 * a[0] - 4 * b[1], 16 * a[1] - 4 * b[0])


_PI_F = _pi_frac()
PI = Iv.of_frac_bounds(*_PI_F)


def zeta6_iv():
    lo = _PI_F[0] ** 6 / 945
    hi = _PI_F[1] ** 6 / 945
    return Iv.of_frac_bounds(lo, hi)


def _log2_frac(digits=PREC + 15):
    """log 2 = 2 atanh(1/3), all-positive series, geometric remainder."""
    y = Fraction(1, 3); y2 = y * y
    eps = Fraction(1, 10 ** digits)
    acc = Fraction(0); term = y; j = 0
    while True:
        acc += term / (2 * j + 1)
        rem = term / ((2 * j + 1) * (1 - y2))
        if rem < eps:
            break
        term *= y2; j += 1
    return (2 * acc, 2 * (acc + rem))


_LOG2_F = _log2_frac()
LOG2 = Iv.of_frac_bounds(*_LOG2_F)


def log_frac(x, digits=PREC + 15):
    """Rigorous (lo,hi) Fraction pair enclosing log(x) for a positive Fraction x."""
    assert x > 0
    num, den = x.numerator, x.denominator
    k = num.bit_length() - den.bit_length()
    while Fraction(2) ** k > x:
        k -= 1
    while Fraction(2) ** (k + 1) <= x:
        k += 1
    m = x / Fraction(2) ** k
    assert 1 <= m < 2
    y = (m - 1) / (m + 1)
    y2 = y * y
    eps = Fraction(1, 10 ** digits)
    acc = Fraction(0); term = y; j = 0
    while True:
        acc += term / (2 * j + 1)
        rem = term / ((2 * j + 1) * (1 - y2))
        if rem < eps:
            break
        term *= y2; j += 1
    lm_lo = 2 * acc
    lm_hi = 2 * (acc + rem)
    if k >= 0:
        return (lm_lo + k * _LOG2_F[0], lm_hi + k * _LOG2_F[1])
    return (lm_lo + k * _LOG2_F[1], lm_hi + k * _LOG2_F[0])


def log_iv(x):
    assert x.lo > 0
    lo = log_frac(Fraction(x.lo))
    hi = log_frac(Fraction(x.hi))
    return Iv.of_frac_bounds(lo[0], hi[1])


def log_int(n):
    lo, hi = log_frac(Fraction(n))
    return Iv.of_frac_bounds(lo, hi)


def sqrt_int(n):
    r = isqrt(n * 10 ** (2 * PREC))
    return Iv(Decimal(r).scaleb(-PREC), Decimal(r + 1).scaleb(-PREC))


# ------------------------------------------------------------------ fast log (Decimal)
def _ilog2(v):
    """integer k with 2^k <= v < 2^(k+1) for a positive Decimal v (exact integer arithmetic)"""
    num, den = v.as_integer_ratio()
    k = num.bit_length() - den.bit_length()
    def pw(j):
        return (1 << j) if j >= 0 else Fraction(1, 1 << (-j))
    while pw(k) > Fraction(num, den):
        k -= 1
    while pw(k + 1) <= Fraction(num, den):
        k += 1
    return k


def _log_point(v, R=4):
    """rigorous (lo,hi) Decimals enclosing log(v) for a positive Decimal v."""
    k = _ilog2(v)
    if k >= 0:
        p = Decimal(2) ** k
        mlo = _F.divide(v, p); mhi = _C.divide(v, p)
    else:
        p = Decimal(2) ** (-k)
        mlo = _F.multiply(v, p); mhi = _C.multiply(v, p)
    for _ in range(R):
        mlo = _F.sqrt(mlo); mhi = _C.sqrt(mhi)
    # y = (m-1)/(m+1)  in [0, 1/2^(R+1))
    ylo = _F.divide(_F.subtract(mlo, Decimal(1)), _C.add(mhi, Decimal(1)))
    yhi = _C.divide(_C.subtract(mhi, Decimal(1)), _F.add(mlo, Decimal(1)))
    if ylo < 0:
        ylo = Decimal(0)
    # atanh series, all terms positive
    y2hi = _C.multiply(yhi, yhi)
    acc_lo = Decimal(0); acc_hi = Decimal(0)
    tlo = ylo; thi = yhi
    j = 0
    while True:
        d = Decimal(2 * j + 1)
        acc_lo = _F.add(acc_lo, _F.divide(tlo, d))
        acc_hi = _C.add(acc_hi, _C.divide(thi, d))
        rem = _C.divide(thi, _C.multiply(d, _F.subtract(Decimal(1), y2hi)))
        if _C.compare(rem, TINYLOG) < 0:
            break
        tlo = _F.multiply(tlo, _C.multiply(ylo, ylo))
        thi = _C.multiply(thi, y2hi)
        j += 1
    sc = Decimal(2) ** (R + 1)
    lo = _F.multiply(sc, acc_lo)
    hi = _C.add(_C.multiply(sc, acc_hi), _C.multiply(sc, rem))
    if k != 0:
        l2lo, l2hi = _LOG2_F
        l2lo = _F.divide(Decimal(l2lo.numerator), Decimal(l2lo.denominator))
        l2hi = _C.divide(Decimal(l2hi.numerator), Decimal(l2hi.denominator))
        kk = Decimal(k)
        if k >= 0:
            lo = _F.add(lo, _F.multiply(l2lo, kk))
            hi = _C.add(hi, _C.multiply(l2hi, kk))
        else:
            lo = _F.add(lo, _F.multiply(l2hi, kk))
            hi = _C.add(hi, _C.multiply(l2lo, kk))
    return lo, hi


TINYLOG = Decimal(10) ** (-(PREC + 5))


def log_iv_fast(x):
    lo = _log_point(x.lo)[0]
    hi = _log_point(x.hi)[1]
    return Iv(lo, hi)
