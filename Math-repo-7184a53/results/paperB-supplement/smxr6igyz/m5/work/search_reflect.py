from math import gcd
for p in [5,13,29,37,53,61,101]:
    found=[]
    for xi in range(1,301):
        N=8*p*xi*xi
        # divisors k positive and negative: T=(8p xi^2)/k integer
        for k in range(1, int(N**0.5)+1):
            if N%k: continue
            for kk in (k, -k, N//k, -N//k):
                if N%kk: continue
                T=N//kk
                if (T-1)%kk!=0: continue
                if gcd(abs(kk),xi)!=1: continue
                u=(1-2*T)%(16*p)
                # Q elements for p ≡5 mod8: u ≡ ±1 mod16, ±1 mod p
                q=(u*u-1)%(32*p)==0
                if q and u not in (1,16*p-1):
                    found.append((xi,kk,T,u))
                    break
            if found: break
        if found: break
    print(p, found[:1])
