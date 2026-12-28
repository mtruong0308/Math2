#!/usr/bin/env python3
"""Exact certificate for the non-split surjective family L_p = U + <16p>, p = 5 mod 8.

Checks, for several primes p = 5 (mod 8):
  * G_p is even, det = -16p, signature (2,1)
  * A_{L_p} = Z/16p, q(x)=1/(32p) for generator x=v/(16p)
  * Q_p = {u mod 16p : u^2 = 1 mod 32p} = {u : u=+-1 mod16 and u=+-1 mod p}, |Q_p|=4
  * explicit M_p in O(L_p) with M_p(v)=w, w === c v mod 16p, c=10p-1
  * c and -1 generate Q_p, so pi is surjective
  * random/bounded search of integral reflections: all have u in {+1,-1}
"""
import sympy as sp
import math
from math import gcd

def is_prime(n):
    if n<2: return False
    for i in range(2,int(math.isqrt(n))+1):
        if n%i==0: return False
    return True

def check_prime(p):
    assert is_prime(p) and p%8==5, p
    s=(5*p-1)//8
    assert (5*p-1)%8==0
    G=sp.Matrix([[0,1,0],[1,0,0],[0,0,16*p]])
    M=sp.Matrix([[p, -8, 16*p],
                 [-8*s*s, 40*s+5, -80*p*s],
                 [s, -5, 16*s+1]])
    assert all(G[i,i]%2==0 for i in range(3))
    assert G.det()==-16*p
    # signature via char poly / eigenvalues: U block signature (1,1), <16p> positive -> (2,1)
    assert sp.Matrix([[0,1],[1,0]]).eigenvals()=={-1:1,1:1}
    assert M.T*G*M==G
    assert abs(M.det())==1
    v=sp.Matrix([0,0,1])
    w=M*v
    assert (w.T*G*w)[0]==16*p
    c=10*p-1
    assert c==16*s+1
    diff=w-c*v
    assert all(sp.Integer(diff[i])%(16*p)==0 for i in range(3)), diff
    # Q
    Q=sorted(u for u in range(16*p) if gcd(u,16*p)==1 and (u*u-1)%(32*p)==0)
    Q2=sorted(u for u in range(16*p) if gcd(u,16*p)==1 and (u%16 in (1,15)) and (u%p in (1,p-1)))
    assert Q==Q2 and len(Q)==4, (p,Q,Q2)
    assert c in Q and c not in (1,16*p-1)
    assert (c*c-1)%(32*p)==0
    # generate Q by c and -1
    gen=set()
    for a in range(2):
        for b in range(2):
            gen.add((pow(c,a,16*p)*pow(16*p-1,b,16*p))%(16*p))
    assert gen==set(Q), (p,gen,Q)
    # bounded reflection check via T parametrization: T=8p*xi^2/k, k|T-1 or T+1
    # directly search small (a,b,xi)
    bad=set()
    for xi in range(-40,41):
        for a in range(-120,121):
            for b in range(-120,121):
                if a==0 and b==0 and xi==0: continue
                k=a*b+8*p*xi*xi
                if k==0: continue
                dv=gcd(gcd(abs(a),abs(b)),abs(16*p*xi))
                if dv%abs(k)!=0: continue
                u=(1 - (16*p*xi*xi)//k)%(16*p)
                if u not in (1,16*p-1):
                    bad.add((u,a,b,xi,k))
    assert not bad, (p,list(bad)[:5])
    print(f"p={p:4d}  2n={16*p:5d}  s={s:4d}  c=10p-1={c:5d}  Q={Q}  M={M.tolist()}  OK")

for p in [5,13,29,37,53,61,101,109,149,157]:
    check_prime(p)
