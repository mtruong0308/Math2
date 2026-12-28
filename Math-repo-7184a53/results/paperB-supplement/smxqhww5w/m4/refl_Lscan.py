import math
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
                ds.append(m//i); ds.append(-m//i)
        i+=1
    return ds

def scan(n, Lmax=200000):
    res={}
    # L nonzero; k = n c^2 / L divides L-1; c^2 = k L / n
    # enumerate L up to Lmax in both signs
    for L in list(range(1,Lmax+1))+list(range(-Lmax,0)):
        if (L-1)%1!=0: pass
        for k in divisors(L-1):
            if k==0: continue
            num=k*L
            if num % n !=0: continue
            c2=num//n
            if c2<0: continue
            c=math.isqrt(c2)
            if c*c!=c2: continue
            if c==0 and k!=0:
                # c=0 -> L? kL=0 impossible unless L=0
                continue
            # check primitive factorization AB=(L-1)/k with gcd(kA,kB,c)=1
            M=(L-1)//k
            # factor pairs
            if M==0:
                pairs=[(1,0),(0,1)]
            else:
                pairs=[(A,M//A) for A in divisors(M) if A!=0]
            ok=False
            for A,B in pairs:
                a,b=k*A,k*B
                if gcd(gcd(abs(a),abs(b)),abs(c))==1:
                    ok=True;break
            if not ok: continue
            u=(1-2*L)%(2*n)
            # verify; L satisfies L|nc^2? k=nc^2/L yes integer
            if L not in res: res[L]=(u,k,c,M,A if ok else None,B if ok else None)
    return res

for n in [40,65,85,104]:
    res=scan(n, 50000)
    us=sorted(set(v[0] for v in res.values()))
    print("n=",n,"| Q=",sorted(u for u in range(2*n) if gcd(u,2*n)==1 and (u*u-1)%(4*n)==0),"u from L<=50000:",us)
    # show L values giving u not +-1
    for L,v in sorted(res.items()):
        if v[0] not in (1,2*n-1):
            print("   L=",L,"u=",v[0],"k,c,M=",v[1:])
            break
