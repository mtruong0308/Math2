"""Exact-rational interval arithmetic.  Every endpoint is a Fraction.
No floating point anywhere on the certified path."""
from fractions import Fraction as Fr
from math import isqrt

TWO = Fr(2)

def _fl(x, bits):          # round Fraction down to a multiple of 2^-bits
    s = Fr(1, 1 << bits)
    return Fr((x / s).numerator // (x / s).denominator) * s

def _ce(x, bits):          # round up
    s = Fr(1, 1 << bits)
    y = x / s
    q = -((-y.numerator) // y.denominator)
    return Fr(q) * s

class Iv:
    __slots__ = ('lo', 'hi')
    def __init__(self, lo, hi=None):
        if hi is None: hi = lo
        assert lo <= hi, (lo, hi)
        self.lo = Fr(lo); self.hi = Fr(hi)
    def __add__(s, o):
        o = as_iv(o); return Iv(s.lo + o.lo, s.hi + o.hi)
    __radd__ = __add__
    def __neg__(s): return Iv(-s.hi, -s.lo)
    def __sub__(s, o):
        o = as_iv(o); return Iv(s.lo - o.hi, s.hi - o.lo)
    def __rsub__(s, o): return as_iv(o) - s
    def __mul__(s, o):
        o = as_iv(o)
        p = [s.lo*o.lo, s.lo*o.hi, s.hi*o.lo, s.hi*o.hi]
        return Iv(min(p), max(p))
    __rmul__ = __mul__
    def inv(s):
        assert s.lo > 0 or s.hi < 0
        return Iv(1/s.hi, 1/s.lo)
    def __truediv__(s, o): return s * as_iv(o).inv()
    def __rtruediv__(s, o): return as_iv(o) / s
    def pow_int(s, k):
        r = Iv(1); b = s
        while k:
            if k & 1: r = r * b
            b = b * b; k >>= 1
        return r
    def tight(s, bits):
        return Iv(_fl(s.lo, bits), _ce(s.hi, bits))
    def __repr__(s): return "[%.20g, %.20g]" % (float(s.lo), float(s.hi))
    def width(s): return s.hi - s.lo
    def mid_str(s, digits=25):
        from decimal import Decimal, getcontext
        getcontext().prec = digits + 10
        d = Decimal((s.lo + s.hi) / 2 * 10**digits) / Decimal(10**digits)
        return str(d.quantize(Decimal(1).scaleb(-digits)))

def as_iv(x):
    if isinstance(x, Iv): return x
    return Iv(Fr(x))

def sqrt_iv(D, bits=400):
    """enclosure of sqrt(D) for integer D>0 nonsquare"""
    k = 4 * bits
    n = isqrt(D * (1 << (2 * k)))
    return Iv(Fr(n, 1 << k), Fr(n + 1, 1 << k))

# ---------- log ----------
def _atanh_bounds(z, bits):
    """z: Fraction, 0 <= z < 1.  Enclosure of atanh(z) = sum z^(2j+1)/(2j+1)."""
    assert 0 <= z < 1
    if z == 0: return Iv(0)
    # number of terms: z^(2J+3)/(1-z^2) < 2^-bits
    J = 1
    z2 = z * z
    while True:
        num = z2 ** (J + 1) if (J+1)*2 <= 64 else z ** (2*J+3)
        # cheap test on logs to avoid huge powers
        import math
        if (2*J+3) * (-math.log2(float(z))) > bits + 4:
            break
        J += 1
        if J > 100000: raise RuntimeError
    part = Fr(0)
    p = z
    for j in range(J + 1):
        part += p / (2 * j + 1)
        p *= z2
    rem = p / ((2 * J + 3) * (1 - z2))      # >= sum_{j>J} z^(2j+1)/(2j+1)
    return Iv(part, part + rem)

_log2_cache = {}
def log2_iv(bits):
    key = bits
    if key not in _log2_cache:
        _log2_cache[key] = (2 * _atanh_bounds(Fr(1, 3), bits)).tight(bits)
    return _log2_cache[key]

def log_iv(x, bits):
    """enclosure of log(x) for Iv x with x.lo > 0 (monotone)."""
    return Iv(_log_pos(x.lo, bits, up=False), _log_pos(x.hi, bits, up=True))

def _log_pos(x, bits, up):
    assert x > 0
    # x = m * 2^k with m in [1,2)
    k = x.numerator.bit_length() - x.denominator.bit_length()
    if Fr(2) ** k > x: k -= 1
    if Fr(2) ** (k + 1) <= x: k += 1
    m = x / Fr(2) ** k
    assert 1 <= m < 2, (x, k, m)
    z = (m - 1) / (m + 1)
    a = _atanh_bounds(z, bits + 8)
    lg = (Iv(2) * a).tight(bits + 8)
    if k == 0:
        return lg.hi if up else lg.lo
    L2 = log2_iv(bits + 8)
    if k > 0:
        part = Iv(k) * L2
    else:
        part = Iv(k) * Iv(L2.lo, L2.hi)   # k<0 flips
    tot = (lg + part).tight(bits)
    return tot.hi if up else tot.lo

# ---------- pi ----------
def _arctan_inv_q_bounds(q, bits):
    """enclosure of arctan(1/q), q positive integer >=2 (alternating series)."""
    assert q >= 2
    x = Fr(1, q); x2 = x * x
    term = x; s = Fr(0); j = 0
    sgn = 1
    while term * Fr(1, 2*j+1) * Fr(1, q) > Fr(1, 1 << (bits + 2)) or j < 3:
        s += sgn * term / (2*j + 1)
        term *= x2; sgn = -sgn; j += 1
        if j > 10000: break
    nxt = term / (2*j + 1)          # bounds the tail of an alternating decreasing series
    return Iv(s - nxt, s + nxt)

def pi_iv(bits=400):
    """Machin: pi = 16 arctan(1/5) - 4 arctan(1/239)."""
    a = _arctan_inv_q_bounds(5, bits + 10)
    b = _arctan_inv_q_bounds(239, bits + 10)
    return (Iv(16) * a - Iv(4) * b).tight(bits)

def zeta6_iv(bits=400):
    return (pi_iv(bits + 20).pow_int(6) / Iv(945)).tight(bits)
