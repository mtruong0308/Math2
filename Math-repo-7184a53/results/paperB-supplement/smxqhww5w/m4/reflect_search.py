import math
from math import gcd

def search(n, B=200):
    # L = U + <2n>, w=ae+bf+cv, k=ab+n c^2, integrality k | gcd(a,b,2nc)
    res={}
    for c in range(-B,B+1):
        for a in range(-B,B+1):
            for b in range(-B,B+1):
                if a==0 and b==0 and c==0: continue
                k=a*b+n*c*c
                if k==0: continue
                dv=gcd(gcd(abs(a),abs(b)),abs(2*n*c))
                if dv % abs(k)!=0: continue
                # primitive w? reflection depends on primitive; if w not primitive, still integral reflection, but check
                g=gcd(gcd(abs(a),abs(b)),abs(c))
                if g!=1: continue
                # u mod 2n
                m=2*n*c*c
                assert m % k==0, (a,b,c,k)
                u=(1 - m//k) % (2*n)
                res.setdefault(u, (a,b,c,k,dv))
    return res
for n in [1,2,3,4,5,6,7,8,9,10,12]:
    r=search(n,60)
    print("n=",n,"2n=",2*n,"u values:",sorted(r.keys()))
    for u,t in sorted(r.items()):
        print("    u=",u,"w=",t)
