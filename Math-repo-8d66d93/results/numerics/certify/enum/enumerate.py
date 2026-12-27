"""Certified enclosures for  a_eta(sqrt D) = (2 zeta(6)/log eps_D) * sum_{rho} N_rho^{-3}
for D = 7,10,11,13 (plus the calibration cases D=2,3).
All endpoint arithmetic is exact (fractions.Fraction); no floating point is used
anywhere in the certified path.

Tail bound (proved in tail_bound.md, lemma 2):  for e = u+v sqrt D the fundamental
solution of u^2-Dv^2=1 and X' > 0,
   sum_{reduced (p,q): N>X'} N^{-3}
     <= sum_{q>=1} [ (P_q^2-Dq^2)^{-3} + min( d_q^{-6}+d_q^{-5}/5,
                        (d_q(2c_q+d_q))^{-3} + (16c_q^3)^{-1} d_q^{-2}/2 + (2c_q)^{-5}/5 ) ]
with c_q = sqrt(D) q, P_q = max(ceil(u q/v), floor(sqrt(D q^2+X'))+1), d_q = P_q - c_q.
"""
from fractions import Fraction as Fr
from math import isqrt, gcd
from ivlib import Iv, sqrt_iv, log_iv, pi_iv, zeta6_iv
import json, sys, time

# ---------------- fundamental unit -----------------
def fund_unit(D):
    """(u,v) with u^2-Dv^2=1, v minimal >0.  Exact."""
    v = 1
    while True:
        n = D * v * v + 1
        u = isqrt(n)
        if u * u == n:
            return (u, v)
        v += 1

def has_neg_pell(D, limit=10**6):
    v = 1
    while v <= limit:
        n = D * v * v - 1
        u = isqrt(n)
        if u * u == n:
            return (u, v)
        v += 1
    return None

# ---------------- enumeration of reduced primitive pairs ---------------
def count_pairs(D, X, do_gcd=True):
    """dict n -> #{reduced primitive (p,q): q>=1, p/q >= u/v, p>sqrt(D)q, N=n <= X}"""
    u, v = fund_unit(D)
    cnt = {}
    qmax = v * (isqrt(X) + 1) + 1
    # no reduced pair with N<=X beyond qmax:  N >= q^2/v^2 > X
    for q in range(1, qmax + 3):
        pmin = -((-u * q) // v)
        if q > qmax:
            assert pmin * pmin - D * q * q > X, (D, X, q)
    for q in range(1, qmax + 1):
        pmin = -((-u * q) // v)                     # ceil(u q / v)
        pmax = isqrt(D * q * q + X)                 # largest p with N <= X
        if pmin > pmax: continue
        base = D * q * q
        for p in range(pmin, pmax + 1):
            if do_gcd and gcd(p, q) != 1: continue
            n = p * p - base
            cnt[n] = cnt.get(n, 0) + 1
    return cnt

# ---------------- exact fixed point summation ------------------
def fixed_point_sum(cnt, lo_n=None, hi_n=None, K=192):
    """Iv enclosing sum_{n with c_n} c_n n^{-3}, restricted to lo_n < n <= hi_n.
    All integer arithmetic: floor/ceil of 2^K/n^3."""
    S = 1 << K
    lo = 0; hi = 0; terms = 0
    for n, c in cnt.items():
        if lo_n is not None and n <= lo_n: continue
        if hi_n is not None and n > hi_n: continue
        n3 = n * n * n
        q, r = divmod(S, n3)
        lo += c * q
        hi += c * (q + 1 if r else q)
        terms += 1
    return Iv(Fr(lo, S), Fr(hi, S)), terms

# ---------------- sharpened tail bound ------------------
def tail_bound(D, X, bits=140, T=200):
    """Provable upper bound for sum_{reduced pairs, N>X} N^{-3}  (Lemma 2 of tail_bound.md).
    Pure integer arithmetic on a 2^-T grid; every rounding is upward."""
    u, v = fund_unit(D)
    b = bits
    slo = isqrt(D << (2 * b))              # slo/2^b <= sqrt D <= (slo+1)/2^b
    shi = slo + 1
    # eps = u + v sqrt D <= (u*2^b + v*shi)/2^b
    epsn = u * (1 << b) + v * shi
    def ce(a, bb):        # ceil(a/bb) for positive integers
        return -((-a) // bb)
    total = 0
    q0 = v * isqrt(X) + 2
    UB = 1 << b
    for q in range(1, q0 + 1):
        P = max(-((-u * q) // v), isqrt(D * q * q + X) + 1)
        dn = P * UB - q * shi            # delta = dn/2^b > 0
        cn = q * slo                     # c = cn/2^b <= sqrt(D) q
        assert dn > 0 and cn > 0
        nP = P * P - D * q * q
        fP = ce(1 << T, nP ** 3)
        dn2, dn5, dn6 = dn * dn, dn ** 5, dn ** 6
        cn3, cn5 = cn ** 3, cn ** 5
        B1 = ce(1 << (T + 6 * b), dn6) + ce(1 << (T + 5 * b), 5 * dn5)
        w = 2 * cn + dn
        B2 = ce(1 << (T + 6 * b), (dn * w) ** 3) + ce(1 << (T + 5 * b), 32 * cn3 * dn2) \
             + ce(1 << (T + 5 * b), 160 * cn5)
        total += fP + min(B1, B2)
    # q > q0:  d_q >= q/(v eps), c_q >= sqrt(D) q
    #  term1 <= (v eps/(2 sqrtD))^3 q^-6,  term2 <= v^2 eps^2/(32 D^{3/2}) q^-5,
    #  term3 <= 1/(160 D^{5/2}) q^-5
    sd = Fr(slo, UB)                       # 0 < sd <= sqrt(D)
    epsf = Fr(epsn, UB)                    # eps <= epsf
    K1 = Fr(v * v) * epsf ** 2 / (32 * D * sd) + Fr(1) / (160 * D * D * sd)
    K2 = (Fr(v) * epsf / (2 * sd)) ** 3
    rem = K1 / (4 * q0 ** 4) + K2 / (5 * q0 ** 5)
    return Fr(total, 1 << T) + rem

def standard_bound(D, X):
    """v*((2/3)X^{-3/2}+X^{-5/2}), the bound printed in the task."""
    u, v = fund_unit(D)
    from fractions import Fraction
    sq = sqrt_iv(D, 400)
    X12 = Fr(isqrt(X * 10**60), 10**30)   # lower bound for sqrt(X)
    return Fr(v) * (Fr(2, 3) / (X12 * X) + 1 / (X * X * X12))

# ---------------- assembly ------------------
def certify(D, X, bits=256, K=192):
    t0 = time.time()
    u, v = fund_unit(D)
    sq = sqrt_iv(D, bits + 100)
    eps_iv = Iv(Fr(u)) + Iv(Fr(v)) * sq
    logeps = log_iv(eps_iv, bits)
    z6 = zeta6_iv(bits)
    cnt = count_pairs(D, X)
    S, nterms = fixed_point_sum(cnt, K=K)
    tb = tail_bound(D, X, bits=120)
    Tail = Iv(Fr(0), tb)
    fac = Iv(2) * z6 / logeps
    lo = (fac * S).lo
    hi = (fac * (S + Tail)).hi
    return dict(D=D, u=u, v=v, X=X, lo=lo, hi=hi, width=hi - lo,
                S_lo=S.lo, S_hi=S.hi, tail=tb, logeps_lo=logeps.lo, logeps_hi=logeps.hi,
                zeta6_lo=z6.lo, pairs=sum(cnt.values()), distinct=len(cnt),
                fac_lo=fac.lo, fac_hi=fac.hi, time=time.time() - t0)

def show(r, digits=30):
    from decimal import Decimal, getcontext
    getcontext().prec = digits + 12
    def dec(f):
        return Decimal(f.numerator) / Decimal(f.denominator)
    print("D=%d  eps=%d+%d sqrt(%d)" % (r['D'], r['u'], r['v'], r['D']))
    print("   lo  %s" % (dec(r['lo']).quantize(Decimal(1).scaleb(-digits))))
    print("   hi  %s" % (dec(r['hi']).quantize(Decimal(1).scaleb(-digits))))
    print("   w   %.3e   pairs=%d distinct=%d  tail<=%.3e  t=%.1fs"
          % (float(r['width']), r['pairs'], r['distinct'], float(r['tail']), r['time']))
