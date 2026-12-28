import math, sys
from math import gcd

def divisors(m):
    m=abs(m)
    if m==0: return [0]
    ds=[]
    i=1
    while i*i<=m:
        if m%i==0:
            ds.append(i); ds.append(-i)
            if i!=m//i:
                ds.append(m//i); ds.append(-(m//i))
        i+=1
    return ds

def reflections_for_n(n, C):
    Q=set(u for u in range(2*n) if gcd(u,2*n)==1 and (u*u-1)%(4*n)==0)
    us=set()
    ex={}
    for c in range(-C,C+1):
        if c==0: continue
        g=gcd(abs(n*c*c), abs(2*n*c))
        for k in divisors(g):
            if k==0: continue
            num=k - n*c*c
            if num % (k*k)!=0: continue
            M=num//(k*k)
            if M==0:
                pairs=[(1,0),(0,1)]
            else:
                pairs=[(A,M//A) for A in divisors(M) if A!=0]
            for A,B in pairs:
                a,b=k*A,k*B
                if gcd(gcd(abs(a),abs(b)),abs(c))!=1: continue
                u=(1 - (2*n*c*c)//k) % (2*n)
                if u not in us:
                    us.add(u); ex[u]=(a,b,c,k)
    return Q,us,ex

n=int(sys.argv[1]); C=int(sys.argv[2])
Q,us,ex=reflections_for_n(n,C)
print("n",n,"2n",2*n,"Q",sorted(Q),"refl",sorted(us),"missing",sorted(Q-us))
for u in sorted(Q-us):
    print("  missing",u)
for u in sorted(us):
    print("  u",u,"ex",ex[u])
