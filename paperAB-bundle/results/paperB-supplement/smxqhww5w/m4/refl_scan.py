import math
from math import gcd

def divisors(m):
    m=abs(m)
    if m==0: return [0]
    ds=set()
    for i in range(1,int(math.isqrt(m))+1):
        if m%i==0:
            ds.add(i); ds.add(-i); ds.add(m//i); ds.add(-m//i)
    return ds

def reflection_us(n, C=80):
    """Return set of u mod 2n realized by integral primitive reflections in L=U+<2n>."""
    us=set()
    examples={}
    for c in range(-C,C+1):
        # k divides gcd(n c^2, 2 n c); also k !=0
        g=gcd(abs(n*c*c), abs(2*n*c))
        if g==0:
            continue
        for k in divisors(g):
            if k==0: continue
            num=k - n*c*c
            if num % (k*k)!=0: continue
            M=num//(k*k)  # AB=M
            # factor pairs A*B=M
            for A in divisors(M):
                if M==0:
                    pairs=[(1,0),(0,1)]
                else:
                    B=M//A
                    pairs=[(A,B)]
                for A_,B_ in pairs:
                    a=k*A_; b=k*B_
                    if gcd(gcd(abs(a),abs(b)),abs(c))!=1: continue
                    # check integrality
                    if gcd(gcd(abs(a),abs(b)),abs(2*n*c)) % abs(k)!=0: continue
                    u=(1 - (2*n*c*c)//k) % (2*n)
                    us.add(u)
                    if u not in examples: examples[u]=(a,b,c,k)
    return us,examples

def Q_units(n):
    m=2*n
    return set(u for u in range(m) if gcd(u,m)==1 and (u*u-1)%(4*n)==0)

if __name__=="__main__":
    for n in range(1,121):
        Q=Q_units(n)
        if len(Q)>=4:
            us,ex=reflection_us(n, 60)
            # note u values should be in Q
            miss=Q-us
            if miss:
                print("n=",n,"2n=",2*n,"|Q|=",len(Q),"Q=",sorted(Q),"refl=",sorted(us),"MISSING",sorted(miss))
