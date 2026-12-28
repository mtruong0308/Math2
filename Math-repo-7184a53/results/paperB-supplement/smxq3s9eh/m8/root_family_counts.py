#!/usr/bin/env python3
"""Exact section/class counts for rank-1 and irreducible ADE root lattices.

All arithmetic is integer/Fraction.  The theoretical formulae are proved in report.md;
this script enumerates the finite sets involved where small enough and checks the
closed forms.
"""
from fractions import Fraction
from math import factorial, gcd, comb
from itertools import product, permutations

# ---------- number-theoretic utilities ----------
def prime_factors(n):
    out = []
    d = 2
    while d*d <= n:
        if n % d == 0:
            e = 0
            while n % d == 0:
                n //= d; e += 1
            out.append((d,e))
        d += 1 if d == 2 else 2
    if n > 1: out.append((n,1))
    return out

def omega_odd(n):
    return sum(1 for p,e in prime_factors(n) if p != 2)

def root_count_mod(N, condition_mod):
    """# {u mod N : gcd(u,N)=1 and u^2 = 1 mod condition_mod}."""
    # condition_mod is a multiple of N in all uses, so representative mod N does not
    # affect u^2 mod condition_mod only when N divides condition_mod and 2N?  We use
    # the canonical 0<=u<N; for our conditions either N | M and (u+N)^2-u^2=2uN+N^2;
    # when M=2N and N even this is 0 mod 2N, so well-defined.
    return sum(1 for u in range(N) if gcd(u,N)==1 and (u*u-1) % condition_mod == 0)

def rank1_aut_count(N):
    assert N % 2 == 0 and N >= 2
    return root_count_mod(N, 2*N)

def rank1_formula_count(N):
    a = 0
    r = N
    while r % 2 == 0:
        a += 1; r //= 2
    assert a >= 1
    c = 1 if a == 1 else 2   # a=1 -> 1; a>=2 -> 2
    return c * (2**omega_odd(r))

def A_disc_aut_count(n):
    m = n+1
    M = m if m % 2 == 1 else 2*m
    return root_count_mod(m, M)

def A_formula_count(n):
    m=n+1
    a=0; r=m
    while r%2==0:
        a+=1; r//=2
    if a <= 1:
        return 2**omega_odd(r)
    else:
        return 2**(omega_odd(r)+1)

def involutions_S(N):
    """# elements w in S_N with w^2=1 = sum over k transpositions."""
    return sum(factorial(N)//(2**k * factorial(k) * factorial(N-2*k))
               for k in range(N//2+1))

def involution_classes_S(N):
    return N//2 + 1

# ---------- D_n: signed permutation involutions with odd sign count ----------
def Dn_sections_bruteforce(n):
    """Enumerate signed permutations (perm, signs) in B_n with M^2=1 and odd sign."""
    cnt = 0
    for p in permutations(range(n)):
        # count signs making square 1: each 2-cycle has 2 choices; fixed points free
        # but we need odd total sign count.  We enumerate all 2^n signs for small n.
        for signs in product((1,-1), repeat=n):
            # M e_i = signs[i] e_{p[i]}; M^2 e_i = signs[i]*signs[p[i]] e_{p[p[i]]}
            ok = True
            for i in range(n):
                if p[p[i]] != i or signs[i]*signs[p[i]] != 1:
                    ok=False; break
            if ok and sum(1 for s in signs if s==-1) % 2 == 1:
                cnt += 1
    return cnt

def Dn_sections_formula(n):
    total=0
    for t in range((n-1)//2+1):
        f=n-2*t
        assert f>=1
        total += factorial(n) * (2**(f-1)) // (factorial(t)*factorial(f))
    return total

def Dn_classes_formula(n):
    if n % 2 == 0:
        h=n//2
        return h*(h+1)//2
    else:
        h=(n-1)//2
        return (h+1)*(h+2)//2

def Dn_bruteforce_class_tuples(n):
    """Tuples (a,b,t): a positive fixed, b odd negative fixed, t 2-cycles."""
    out=[]
    for b in range(1,n+1,2):
        for t in range((n-b)//2+1):
            a=n-b-2*t
            out.append((a,b,t))
    return out

# ---------- E8 wreath powers, using certified Sage constants ----------
W_E8 = 696729600
I_W_E8 = 199952      # involutions including identity
C_INV_E8 = 10        # W(E8)-conjugacy classes of involutions
C_ALL_E8 = 112       # total W(E8)-conjugacy classes

def multiset_count(c,k):
    return comb(c+k-1,k) if k>0 else 1

def wreath_involution_count(r, W=W_E8, I=I_W_E8):
    ans=0
    for t in range(r//2+1):
        f=r-2*t
        perms = factorial(r)//(2**t * factorial(t) * factorial(f))
        ans += perms * (W**t) * (I**f)
    return ans

def wreath_involution_classes(r, cinv=C_INV_E8):
    # A 2-cycle involution (w,w^{-1}) is conjugate to the pure transposition,
    # so only the f=r-2t fixed points carry involution conjugacy classes of W.
    ans=0
    for t in range(r//2+1):
        f=r-2*t
        ans += multiset_count(cinv,f)
    return ans

def main():
    # tiny consistency check of the wreath formulas: C2 wr S2 = D8 has 6 involutions
    # (including identity) and 4 involution conjugacy classes.
    assert wreath_involution_count(2, W=2, I=2) == 6
    assert wreath_involution_classes(2, cinv=2) == 4
    print("=== Rank 1: <N>, even N ===")
    print("N  |Aut(disc)|  formula  surj?  sections classes")
    for N in range(2, 65, 2):
        a=rank1_aut_count(N); b=rank1_formula_count(N)
        assert a==b,(N,a,b)
        surj = (a <= 2)
        print(f"{N:2d}  {a:2d}          {b:2d}       {str(surj):5s}    {1 if surj else 0}        {1 if surj else 0}")

    print("\n=== A_n, n=2..31 (m=n+1) ===")
    print("n  m  |Aut| formula Q_order surj? sections classes")
    for n in range(2,32):
        m=n+1
        ac=A_disc_aut_count(n); fc=A_formula_count(n)
        assert ac==fc,(n,m,ac,fc)
        surj = (ac==2)
        if surj:
            sec=involutions_S(m); cls=involution_classes_S(m)
        else:
            sec=cls=0
        print(f"{n:2d} {m:2d}  {ac:2d}      {fc:2d}      {ac:2d}      {str(surj):5s}   {sec:8d}  {cls:3d}")

    print("\n=== D_n, n=5..16 ===")
    print("n mod8 Q_order surj? sections classes")
    # Q_order: 6 only for n=4 mod8 and n>=12 (D12,D20,...); C2 otherwise.
    for n in range(5,17):
        qord = 6 if (n%8==4) else 2
        surj = (qord==2)
        if surj:
            sec=Dn_sections_formula(n); cls=Dn_classes_formula(n)
            # brute check small n
            if n <= 7:
                sb=Dn_sections_bruteforce(n)
                assert sb==sec,(n,sb,sec)
            ct=len(Dn_bruteforce_class_tuples(n))
            assert ct==cls,(n,ct,cls)
        else:
            sec=cls=0
        print(f"{n:2d}   {n%8}     {qord}      {str(surj):5s}  {sec:8d}  {cls:3d}")

    print("\n=== E6,E7,E8 ===")
    print("E6: sections=892 (=#involutions W(E6)), N-classes=5")
    print("E7/E8: quotient trivial, sections=1, classes=1")

    print("\n=== W(E8)^r (r=1..4): Hom(C2,-) count and conjugacy classes ===")
    for r in range(1,5):
        I=wreath_involution_count(r); C=wreath_involution_classes(r)
        print(f"r={r}: sections={I}  classes={C}")
        # check multiplicative consequences for base A_n/D_n/E6
    print("\nBase multipliers for E8^r stabilisation:")
    for r in range(1,4):
        print(f"r={r}: I={wreath_involution_count(r)}, c={wreath_involution_classes(r)}")
        print(f"  A_4 (26,3) -> {26*wreath_involution_count(r)}, {3*wreath_involution_classes(r)}")
        print(f"  D_6 (632,6) -> {632*wreath_involution_count(r)}, {6*wreath_involution_classes(r)}")
        print(f"  E_6 (892,5) -> {892*wreath_involution_count(r)}, {5*wreath_involution_classes(r)}")

if __name__ == '__main__':
    main()
