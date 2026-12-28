"""Exact arithmetic in cyclotomic fields Q(zeta_N) and quadratic Gauss sums
of finite metric groups (A,q), q: A -> Q/Z.

Conventions (reality.tex def:metric):
  q(nx)=n^2 q(x), b(x,y)=q(x+y)-q(x)-q(y) nondegenerate,
  tau(q) = |A|^{-1/2} sum_{a in A} exp(2 pi i q(a)) = exp(2 pi i c(A,q)/8).
For an even integral lattice L with Gram matrix G, discriminant form
  q_L(x+L) = (x,x)/2 mod 1 on A_L = L^*/L
gives tau(q_L) = exp(2 pi i sig(G)/8)  (Milgram).
"""
from fractions import Fraction
from math import gcd, lcm, isqrt
from functools import reduce
import itertools

try:
    from sympy import cyclotomic_poly, Poly
    _HAS_SYMPY = True
except Exception:
    _HAS_SYMPY = False

_phi_cache = {}

def cyclotomic_coeffs(N):
    """Monic integer coefficients [c0,...,c_{phi}] of Phi_N, low to high."""
    if N in _phi_cache:
        return _phi_cache[N]
    if _HAS_SYMPY:
        import sympy as sp
        x = sp.Symbol('x')
        p = sp.Poly(sp.cyclotomic_poly(N, x), x)
        coeffs = [int(c) for c in p.all_coeffs()][::-1]  # low->high, monic
    else:
        raise RuntimeError("sympy needed")
    _phi_cache[N] = coeffs
    return coeffs

class Cyc:
    """Element of Q(zeta_N): sum coeffs[k] zeta_N^k, reduced mod Phi_N.
    coeffs are Fractions (exact)."""
    __slots__ = ('N', 'c', 'phi')
    def __init__(self, N, coeffs=None):
        self.N = N
        Phi = cyclotomic_coeffs(N)
        d = len(Phi) - 1
        self.phi = d
        if coeffs is None:
            self.c = tuple(Fraction(0) for _ in range(d))
            return
        # coeffs may be longer than d; reduce
        a = [Fraction(x) for x in coeffs]
        if len(a) < d:
            a += [Fraction(0)] * (d - len(a))
        # Phi monic: x^d = -sum_{k<d} Phi[k] x^k
        for k in range(len(a) - 1, d - 1, -1):
            ck = a[k]
            if ck:
                a[k] = Fraction(0)
                for j in range(d):
                    if Phi[j]:
                        a[k - d + j] -= ck * Phi[j]
        self.c = tuple(a[:d])
    @staticmethod
    def zero(N): return Cyc(N)
    @staticmethod
    def one(N):
        return Cyc(N, [Fraction(1)])
    @staticmethod
    def zeta(N, k):
        k %= N
        return Cyc(N, [Fraction(0)] * k + [Fraction(1)])
    def __add__(self, other):
        if isinstance(other, int): other = Cyc(self.N, [Fraction(other)])
        assert self.N == other.N
        return Cyc(self.N, [a + b for a, b in zip(self.c, other.c)])
    __radd__ = __add__
    def __neg__(self):
        return Cyc(self.N, [-a for a in self.c])
    def __sub__(self, other):
        return self + (-other)
    def __mul__(self, other):
        if isinstance(other, int):
            return Cyc(self.N, [a * other for a in self.c])
        assert self.N == other.N
        d = self.phi
        conv = [Fraction(0)] * (2 * d - 1)
        a, b = self.c, other.c
        for i, ai in enumerate(a):
            if ai:
                for j, bj in enumerate(b):
                    if bj:
                        conv[i + j] += ai * bj
        return Cyc(self.N, conv)
    def __rmul__(self, other):
        return self.__mul__(other)
    def __eq__(self, other):
        if isinstance(other, int): other = Cyc(self.N, [Fraction(other)])
        return self.N == other.N and self.c == other.c
    def __hash__(self):
        return hash((self.N, self.c))
    def __repr__(self):
        nz = [(k, v) for k, v in enumerate(self.c) if v]
        return "Cyc(%d, %s)" % (self.N, nz)
    def as_float(self):
        import cmath
        z = cmath.exp(2j * cmath.pi / self.N)
        return sum(float(v) * z ** k for k, v in enumerate(self.c) if v)

def _kronecker(D, a):
    """Kronecker symbol (D/a) for fundamental discriminant D and integer a."""
    # simple implementation sufficient for |D| modest (a up to |D|-1)
    from sympy import kronecker_symbol
    return int(kronecker_symbol(D, a))

def sqrt_int_in_cyc(n, N):
    """Return sqrt(n) as an element of Q(zeta_N), assuming it exists (N multiple
    of the conductor of Q(sqrt n)).  n positive integer."""
    r = isqrt(n)
    if r * r == n:
        return Cyc(N, [Fraction(r)])
    # squarefree part
    d = n; f = 1
    p = 2
    m = n
    # factor m
    fac = {}
    mm = m
    p = 2
    while p * p <= mm:
        while mm % p == 0:
            fac[p] = fac.get(p, 0) + 1
            mm //= p
        p += 1 if p == 2 else 2
    if mm > 1:
        fac[mm] = fac.get(mm, 0) + 1
    d = 1; f = 1
    for p, e in fac.items():
        f *= p ** (e // 2)
        if e % 2:
            d *= p
    # fundamental discriminant of Q(sqrt d)
    D = d if d % 4 == 1 else 4 * d
    if N % abs(D) != 0 or N % 4 != 0:
        raise ValueError("Q(zeta_%d) does not contain sqrt(%d) via this construction" % (N, n))
    coeffs = [Fraction(0)] * (N)
    for a in range(1, abs(D)):
        kr = _kronecker(D, a)
        if kr:
            coeffs[(a * (N // abs(D))) % N] += kr
    sqD = Cyc(N, coeffs)
    if d % 4 == 1:
        sqd = sqD
    else:
        # D = 4d, sqrt(D) = 2 sqrt(d)
        sqd = Cyc(N, [x / 2 for x in sqD.c])
    return sqd * f

def gauss_sum_c(A, qvals, n=1):
    """Exact tau_n(q) = |A|^{-1/2} sum_{a in A} exp(2 pi i n q(a)) as root of unity.
    A: tuple of moduli (n_i).  qvals: dict mapping exponent tuple -> Fraction (mod 1)
    or callable returning Fraction mod 1.
    Returns (c mod 8, Sigma as Cyc, N used).  Exact: finds c with
    Sigma = sqrt(|A|) zeta_8^c in Q(zeta_N), N = lcm(M, 8, |D|).
    """
    mods = tuple(A)
    size = 1
    for m in mods: size *= m
    elems = list(itertools.product(*[range(m) for m in mods]))
    if callable(qvals):
        vals = {x: (qvals(x) * n) % 1 for x in elems}
    else:
        vals = {x: (qvals[x] * n) % 1 for x in elems}
    M = 8
    for v in vals.values():
        M = lcm(M, v.denominator)
    # squarefree part of size
    mm = size; d = 1; f = 1
    p = 2
    while p * p <= mm:
        e = 0
        while mm % p == 0:
            mm //= p; e += 1
        f *= p ** (e // 2)
        if e % 2: d *= p
        p += 1 if p == 2 else 2
    if mm > 1: d *= mm
    D = d if d % 4 == 1 else 4 * d
    N = lcm(M, abs(D)) if d != 1 else M
    N = lcm(N, 8)
    # accumulate Sigma = sum zeta_N^{v*N}
    cnt = {}
    for v in vals.values():
        e = (v.numerator * (N // v.denominator)) % N
        cnt[e] = cnt.get(e, 0) + 1
    sig = Cyc(N)
    for e, mult in cnt.items():
        sig = sig + Cyc.zeta(N, e) * mult
    sq = sqrt_int_in_cyc(size, N)
    # find c in 0..7 with sig == sq * zeta_8^c
    z8 = Cyc.zeta(N, N // 8)
    zc = Cyc.one(N)
    cs = []
    for c in range(8):
        if sig == sq * zc:
            cs.append(c)
        zc = zc * z8
    assert len(cs) == 1, ("gauss_sum_c failed", A, size, len(cs), [v for v in vals.values()][:10])
    return cs[0], sig, N

def lattice_discriminant_form(G):
    """For an even integral symmetric matrix G (list of lists, ints), return
    (A_mods, qvals) describing (L^*/L, q) with q(x)=(x,x)/2 mod 1, where
    A = L^*/L.  Assumes positive or negative definite (or nondegenerate) G.
    Returns dict with basis of A_L in terms of dual coordinates and q table.
    We compute Smith normal form of G to get A_L = Z^d1 x ... and values.
    """
    import sympy as sp
    n = len(G)
    Gm = sp.Matrix(G)
    # Smith normal form: U G V = S (integer unimodular U,V)
    # sympy smith_normal_form
    from sympy.matrices.normalforms import smith_normal_form
    S = smith_normal_form(Gm)
    diag = [int(S[i, i]) for i in range(n)]
    mods = tuple(abs(x) for x in diag)
    # We want explicit q values on A_L.  Use rational inverse:
    Ginv = Gm.inv()
    # A basis of L*/L: columns of V * S^{-1} ?  Simpler: enumerate representatives
    # x = Ginv * k, k in Z^n; x mod L.  L*/L = Ginv Z^n / Z^n.
    # Find generators: for each i, column i of Ginv; compute its order in Q^n/Z^n.
    # Instead directly enumerate all x in Ginv Z^n / Z^n by k in product(range(mods)).
    # The dual basis vectors are columns of Ginv; element for k is (Ginv k) mod 1.
    # Deduplicate by fractional part, get q(x) = x^T G x / 2 = (k^T Ginv k)/2.
    seen = {}
    # build reduced fraction tuple function
    from fractions import Fraction
    def frac_vec(k):
        v = Ginv * sp.Matrix(k)
        return tuple(Fraction(int(sp.numer(sp.nsimplify(v[i]))), int(sp.denom(sp.nsimplify(v[i])))) % 1 for i in range(n))
    # enumerate k in product(range(mods))
    qvals = {}
    elems = []
    for k in itertools.product(*[range(m) for m in mods]):
        x = frac_vec(k)
        if x not in qvals:
            # q = (k^T Ginv k)/2 mod 1
            val = sum(sp.Rational(k[i]) * Ginv[i, j] * k[j] for i in range(n) for j in range(n)) / 2
            qvals[x] = Fraction(int(sp.numer(sp.nsimplify(val))), int(sp.denom(sp.nsimplify(val)))) % 1
            elems.append(x)
    # map x (tuple fractional coords in standard basis) to group law: need identification
    # with product of cyclic groups; find structure by enumerating generators.
    # For our uses (Wolfram-free verification), return raw set with addition mod 1.
    return qvals


def gauss_c_list(vals, n=1):
    """vals: list of Fractions q(a) for all a in A (|A| = len(vals)).
    Returns c mod 8 with |A|^{-1/2} sum exp(2 pi i n q(a)) = zeta_8^c."""
    size = len(vals)
    vv = [(v * n) % 1 for v in vals]
    M = 8
    for v in vv:
        M = lcm(M, v.denominator)
    mm = size; d = 1; f = 1
    p = 2
    while p * p <= mm:
        e = 0
        while mm % p == 0:
            mm //= p; e += 1
        f *= p ** (e // 2)
        if e % 2: d *= p
        p += 1 if p == 2 else 2
    if mm > 1: d *= mm
    D = d if d % 4 == 1 else 4 * d
    N = lcm(M, abs(D)) if d != 1 else M
    N = lcm(N, 8)
    cnt = {}
    for v in vv:
        e = (v.numerator * (N // v.denominator)) % N
        cnt[e] = cnt.get(e, 0) + 1
    sig = Cyc(N)
    for e, mult in cnt.items():
        sig = sig + Cyc.zeta(N, e) * mult
    sq = sqrt_int_in_cyc(size, N)
    z8 = Cyc.zeta(N, N // 8)
    zc = Cyc.one(N)
    cs = []
    for c in range(8):
        if sig == sq * zc:
            cs.append(c)
        zc = zc * z8
    assert len(cs) == 1, ("gauss_c_list failed", size, cs)
    return cs[0], sig, N

def sum_roots(vals, n=1):
    """Exact sum sum_a exp(2 pi i n q(a)) as Cyc in Q(zeta_N), N=lcm(denoms,8)."""
    vv = [(v * n) % 1 for v in vals]
    M = 8
    for v in vv:
        M = lcm(M, v.denominator)
    cnt = {}
    for v in vv:
        e = (v.numerator * (M // v.denominator)) % M
        cnt[e] = cnt.get(e, 0) + 1
    sig = Cyc(M)
    for e, mult in cnt.items():
        sig = sig + Cyc.zeta(M, e) * mult
    return sig, M

def cyc_conj(x):
    """Complex conjugate of x in Q(zeta_N): zeta -> zeta^{-1}."""
    N = x.N
    # zeta^k -> zeta^{-k}; build polynomial with reversed exponents mod N
    coeffs = [Fraction(0)] * N
    for k, v in enumerate(x.c):
        if v:
            coeffs[(-k) % N] += v
    return Cyc(N, coeffs)

def cyc_is_real(x):
    return cyc_conj(x) == x

def cyc_norm2(x):
    """|x|^2 = x * conj(x) as Cyc."""
    return x * cyc_conj(x)
