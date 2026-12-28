"""Compute s_min(A,q) via Nikulin's existence theorem (Thm 1.10.1, conditions
A, B, C as restated by Brandhorst-Sonel-Veniani Thm 3.5 and
Skorobogatov-Valloni Thm 5.1).

Conventions: q: A -> Q/Z, b(x,y)=q(x+y)-q(x)-q(y), positive definite
signature (r,0): A(r): r == c(A,q) mod 8.

B: for odd p: l_p(q) <= r; if r = l_p(q), then
   |A| == discr K_p(q) mod (Z_p^x)^2.
   For a block O(p,k,u)=(Z/p^k, u x^2/p^k), K_p block is the rank-1
   Z_p-lattice with Gram 2u p^k, so unit class is 2u.

C: l_2(q) <= r; if r = l_2(q) and q_2 has no C_1 block (i.e. no cyclic
   block of exponent 2), then |A| == +- discr K_2(q) mod (Z_2^x)^2,
   where K_2(q) is the orthogonal sum of rank-1/2 Z_2-lattices for the
   Wall-Durfee blocks C_r(t) (r>=2), E_s, F_s with determinant unit
   classes t (mod 8), -1 = 7 (E_s, since 2^s H det = -2^{2s}), and
   3 (F_s, since 2^s D2, D2=[[2,1],[1,2]], det = 3*2^{2s}).
"""
import sys, itertools
sys.path.insert(0,'scripts')
from math import gcd
from collections import Counter
from metric import MG, canonicalize, primary_part, direct_sum, isometry_search
from cyc import gauss_sum_c
from blocks2 import reps_2power, block_options, gen_multisets, key_of

# cache 2-power class -> list of block multisets and data
_cache2 = {}

def build_cache(e):
    if e in _cache2: return _cache2[e]
    reps, ms, nms = reps_2power(e)
    d = {}
    for g, mlist in zip(reps, ms):
        g = canonicalize(g)
        key = key_of(g)
        d[key] = (g, mlist)
    _cache2[e] = d
    return d

def find_2class(g2):
    """g2 is 2-primary MG; return (rep, mlist) from block multiset enumeration."""
    g2 = canonicalize(g2)
    e = 0; n = g2.size()
    while n % 2 == 0:
        n //= 2; e += 1
    if e == 0:
        return MG((),()), [()]
    cache = build_cache(e)
    key = key_of(g2)
    if key in cache:
        return cache[key]
    # fallback: isometry search among reps
    for k,(rep,mlist) in cache.items():
        if rep.size()==g2.size() and isometry_search(g2,rep) is not None:
            return rep, mlist
    raise KeyError(("2-class not found", g2.mods, g2.a, g2.c, e))

def is_C1_block(b):
    return b[0]=='C' and b[1]==1

def U2_from_multiset(ms):
    """determinant unit class mod 8 of K_2(q) for a block multiset
    (returns None if the multiset contains a C_1 block)."""
    u = 1
    for b in ms:
        if b[0]=='C':
            r,t = b[1], b[2]
            if r == 1:
                return None
            # det of <2^r u> is 2^r u with u = t^{-1} = t mod 8 (t odd)
            u = (u * (t % 8)) % 8
        elif b[0]=='E':
            u = (u * 7) % 8
        elif b[0]=='F':
            u = (u * 3) % 8
        else:
            raise ValueError(b)
    return u

def has_C1(ms):
    return any(is_C1_block(b) for b in ms)

def U2_class(g2):
    """Return (possible U2 values over all block decompositions, hasC1 flags)."""
    rep, mlist = find_2class(g2)
    Us = set(U2_from_multiset(m) for m in mlist if U2_from_multiset(m) is not None)
    c1 = set(has_C1(m) for m in mlist)
    return Us, c1, mlist

# ---------- odd p ----------
def factor(n):
    fac={}
    d=2
    while d*d<=n:
        while n%d==0:
            fac[d]=fac.get(d,0)+1; n//=d
        d += 1 if d==2 else 2
    if n>1: fac[n]=fac.get(n,0)+1
    return fac

def odd_blocks(gp, p):
    """Extract diagonal blocks (p^k, u) of p-primary MG gp (p odd).
    Returns list (k,u) with u unit mod p (only Legendre class needed)."""
    # gp.mods are powers of p; assume diagonalizable; diagonalize by congruence
    # We compute the Legendre symbol contribution of the determinant of K_p
    # directly: K_p(q) is a Z_p-lattice of rank length with disc form gp.
    # We can find its determinant square class from the bilinear form matrix.
    # For diagonal blocks: collect (k,u).
    blocks=[]
    # check cross terms
    if gp.c:
        # diagonalize symmetric form over Z_p by completing square; we do it
        # explicitly on the coefficient matrix.
        pass
    # Build diagonal representation: for each generator i with modulus p^k,
    # q = u_i x_i^2 / p^k  <=> a_i / n_i^2 with n_i=p^k.
    for i,n in enumerate(gp.mods):
        # n=p^k
        k=0; m=n
        while m%p==0: m//=p; k+=1
        assert m==1
        u = gp.a[i] * pow(n, -2, p**k) if False else None
        # q(e_i)=a_i/n^2 = u/n -> u = a_i / n (mod n), as p-adic unit; need mod p
        # a_i/n integer since a_i multiple of n? check
        ai=gp.a[i]
        assert ai % n == 0 or True
        u_mod_pk = (ai // n) % (p**k) if ai % n == 0 else None
        if u_mod_pk is None:
            # n | 2a always; for p odd n|a
            raise ValueError((gp.mods,gp.a,i,p))
        # Legendre class of u mod p
        u_mod_p = u_mod_pk % p
        blocks.append((k,u_mod_p))
    # verify cross terms zero mod gcd
    for (i,j),cij in gp.c.items():
        g=gcd(gp.mods[i],gp.mods[j])
        if cij % g != 0:
            raise ValueError("cross term in odd primary part")
    return blocks

def legendre(a,p):
    a%=p
    if a==0: return 0
    r=pow(a,(p-1)//2,p)
    return 1 if r==1 else -1

def odd_condition_ok(g, p, gp, r):
    """Condition B for odd p at rank r."""
    ell = len(gp.mods)  # number of cyclic summands of p-primary part
    if r < ell: return False, ell
    if r > ell: return True, ell
    # equality: |A| / p^{v} == prod 2u_i mod (Z_p^x)^2
    blocks = odd_blocks(gp,p)
    prod = 1
    for k,u in blocks:
        prod = (prod * (2 % p) * u) % p
    # A_unit = |A| with p-part removed, mod p
    N = g.size()
    while N % p == 0: N//=p
    lhs = legendre(N % p, p)
    rhs = 1
    for k,u in blocks:
        # (2u/p)
        v = (2*u) % p
        rhs *= legendre(v,p)
    return lhs == rhs, ell

def smin(g, verbose=False):
    g = canonicalize(g)
    c = g.gauss_c()[0]
    N = g.size()
    if N == 1:
        return 0
    # primes
    ps = factor(N)
    # primary parts
    prim = {}
    for p in ps:
        gp = primary_part(g,p)
        prim[p] = gp
    # 2-part info
    if 2 in prim:
        g2 = prim[2]
        Us, c1s, mlist = U2_class(g2)
        ell2 = len(g2.mods)
        even_flags = [not has_C1(m) for m in mlist]
        Aodd = N
        while Aodd % 2 == 0: Aodd //= 2
    else:
        Us=set([1]); c1s=set([False]); mlist=[()]; ell2=0; even_flags=[False]; Aodd=N
    # search r
    r = c  # smallest nonnegative ≡ c mod 8
    while True:
        ok = True
        # 2-adic length
        if r < ell2: ok=False
        # 2-adic determinant at equality
        if ok and 2 in prim and r == ell2:
            # condition applies if q2 has no C_1 block (in a decomposition; invariance?)
            # if q2 is even (no C1 in any decomposition)
            if all(even_flags):
                # need exists U in Us with Aodd ≡ ± U mod 8
                good = False
                for U in Us:
                    if Aodd % 8 == U % 8 or Aodd % 8 == (-U) % 8:
                        good = True; break
                if not good: ok = False
            elif any(even_flags):
                # mixed decompositions: treat as not even only if all odd? check
                good = False
                for U,e in zip([U2_from_multiset(m) for m in mlist], even_flags):
                    if e and (Aodd%8 == U%8 or Aodd%8 == (-U)%8):
                        good = True; break
                if not good: ok = False
        # odd p conditions
        if ok:
            for p in ps:
                if p == 2: continue
                good, ell = odd_condition_ok(g,p,prim[p],r)
                if not good: ok=False; break
        if ok:
            return r
        r += 8

if __name__ == "__main__":
    # test on known classes
    tests = {
      'C1(1)': MG.from_blocks([('C',1,1)]),
      'C1(3)': MG.from_blocks([('C',1,3)]),
      'C2(1)': MG.from_blocks([('C',2,1)]),
      'C2(3)': MG.from_blocks([('C',2,3)]),
      'C3(5)': MG.from_blocks([('C',3,5)]),
      'E1': MG.from_blocks([('E',1)]),
      'F1': MG.from_blocks([('F',1)]),
      'E1+F1': MG.from_blocks([('E',1),('F',1)]),
      'x': MG.from_blocks([('U',3,1,1)]),
      'y': MG.from_blocks([('U',3,1,2)]),
      'xx': MG.from_blocks([('U',3,1,1),('U',3,1,1)]),
      'yy': MG.from_blocks([('U',3,1,2),('U',3,1,2)]),
    }
    for name,g in tests.items():
        print(name, g.mods, "c",g.gauss_c()[0], "smin", smin(g))
