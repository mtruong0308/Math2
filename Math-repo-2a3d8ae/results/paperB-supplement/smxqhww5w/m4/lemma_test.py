import math
from math import gcd

def unitary_divisors_of_nc2(n,c):
    # divisors T of n*c^2 with gcd(T, n*c^2/T)=1
    m=n*c*c
    if m==0: return []
    # factor m
    fac={}
    x=m
    d=2
    while d*d<=x:
        while x%d==0:
            fac[d]=fac.get(d,0)+1; x//=d
        d+=1 if d==2 else 2
    if x>1: fac[x]=fac.get(x,0)+1
    ds=[1]
    for p,e in fac.items():
        ds=[a*(p**e) for a in ds]+ds
    return ds

def check_n(n, C=40):
    """Return bad T values (mod n) where Ts=nc^2, gcd(T,s)=1, s | T-1 or T+1, T not 0,1 mod n."""
    bad=set()
    examples={}
    for c in range(1,C+1):
        m=n*c*c
        for T in unitary_divisors_of_nc2(n,c):
            s=m//T
            if s==0: continue
            if T % n in (0,1):
                continue
            if (T-1)%s==0 or (T+1)%s==0:
                r=T%n
                bad.add(r)
                examples.setdefault(r,(c,T,s,(T-1)%s==0))
    return bad,examples

for n in range(1,101):
    Q=[u for u in range(2*n) if gcd(u,2*n)==1 and (u*u-1)%(4*n)==0]
    if len(Q)>=4:
        bad,ex=check_n(n, 30)
        if bad:
            print("n=",n,"|Q|",len(Q),"BAD T mod n",sorted(bad),"ex",ex)
