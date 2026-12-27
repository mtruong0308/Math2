import math
from math import gcd

def factor(m):
    fac={}
    x=m; d=2
    while d*d<=x:
        while x%d==0:
            fac[d]=fac.get(d,0)+1; x//=d
        d+=1 if d==2 else 2
    if x>1: fac[x]=fac.get(x,0)+1
    return fac

def unitary_divs(m):
    fac=factor(m)
    ds=[1]
    for p,e in fac.items():
        ds=[a*(p**e) for a in ds]+ds
    return ds

def Qset(n):
    return set(u for u in range(2*n) if gcd(u,2*n)==1 and (u*u-1)%(4*n)==0)

def refl_necessary_us(n, C=30):
    Q=Qset(n)
    us=set()
    for c in range(1,C+1):
        m=n*c*c
        for T in unitary_divs(m):
            s=m//T
            if (T-1)%s==0:
                u=(1-2*T)%(2*n)
                if u in Q: us.add(u)
            if (T+1)%s==0:
                u=(1+2*T)%(2*n)
                if u in Q: us.add(u)
    return Q,us

def nonreflection_u(n, C=200):
    Q=Qset(n)
    us=set(); ex={}
    for c in range(1,C+1):
        if c*c % (4*n) != 1: continue
        m=(c*c-1)//(4*n)
        if m<0: continue
        ok=False
        if m==0:
            ok=True; pair=(0,1)
        else:
            for A in range(1,m+1):
                if m%A==0:
                    B=m//A
                    for a_,b_ in [(A,-B),(B,-A),(-A,B),(-B,A)]:
                        if gcd(gcd(abs(a_),abs(b_)),c)==1:
                            ok=True;pair=(a_,b_);break
                    if ok: break
        if ok:
            u=c%(2*n)
            if u in Q:
                us.add(u)
                ex.setdefault(u,(c,m,pair))
    return us,ex

res=[]
for n in range(1,301):
    Q=Qset(n)
    if len(Q)!=4: continue
    Qr,ur=refl_necessary_us(n, 15)
    if not (ur <= {1,(2*n-1)%(2*n)}):
        continue
    un,ex=nonreflection_u(n, 400)
    extra=un-{1,(2*n-1)%(2*n)}
    if extra:
        res.append((n,len(Q),sorted(Q),sorted(ur),sorted(un),ex.get(min(extra))))
        print("CANDIDATE n=",n,"2n=",2*n,"Q=",sorted(Q),"refl_nec=",sorted(ur),"nonrefl_u=",sorted(un),"ex=",ex.get(min(extra)))
print("total candidates",len(res))
