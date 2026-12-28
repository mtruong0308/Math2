import mpmath as mp, numpy as np, itertools
mp.mp.dps = 35
pi = mp.pi
# Poisson identity with larger truncation
maxerr = mp.mpf(0)
for (n, s, Ls) in [(1, mp.mpf('0.37'), [mp.mpf('1.3')]),
                   (2, mp.mpf('0.52'), [mp.mpf('0.7'), mp.mpf('2.9')]),
                   (3, mp.mpf('0.21'), [mp.mpf('0.4'), mp.mpf('1.1'), mp.mpf('3.3')])]:
    K = 16; W = 24
    lhs = mp.fsum([mp.e**(-s*mp.fsum([(2*pi*ks[a]/Ls[a])**2 for a in range(n)]))
                   for ks in itertools.product(range(-K,K+1), repeat=n)])
    rhs = mp.fprod(Ls)/(4*pi*s)**(mp.mpf(n)/2) * mp.fsum([mp.e**(-mp.fsum([(w*Ls[a])**2 for a,w in enumerate(ws)])/(4*s))
                   for ws in itertools.product(range(-W,W+1), repeat=n)])
    maxerr = max(maxerr, abs(lhs-rhs)/abs(lhs))
print("Poisson identity (2) max rel err (K=16,W=24):", mp.nstr(maxerr,4))

# P ratios and two-prime sum
NB=400
mu=[0]*(NB+1); mu[1]=1; pr=[]; comp=[False]*(NB+1)
for i in range(2,NB+1):
    if not comp[i]: pr.append(i); mu[i]=-1
    for q in pr:
        if i*q>NB: break
        comp[i*q]=True
        if i%q==0: mu[i*q]=0; break
        mu[i*q]=-mu[i]
def P_mob(s,K=NB):
    s=mp.mpc(s); return mp.fsum([mp.mpf(mu[k])/k*(mp.log(abs(mp.zeta(k*s))) if mp.im(k*s)==0 else mp.log(mp.zeta(k*s))) for k in range(1,K+1)])
P2=P_mob(2); P4=P_mob(4); P6=P_mob(6)
for d,Pd in ((2,P2),(4,P4),(6,P6)):
    print(f"P({d}) = {mp.nstr(Pd,25)}   P/ζ = {mp.nstr(Pd/mp.zeta(d),22)}")
# two-prime double sum
def primes_upto(N):
    s=np.ones(N+1,dtype=bool); s[:2]=False
    for i in range(2,int(N**0.5)+1):
        if s[i]: s[i*i::i]=False
    return np.nonzero(s)[0]
pp = primes_upto(4000).astype(np.float64)
# vectorized double sum
A = pp[:,None]**2 + pp[None,:]**2
s2 = 4*np.sum(A**-2)
print("4 Σ_{p,q≤4000}(p²+q²)^-2 =", f"{s2:.12f}", " note 0.1512642857192965")
print("4 zeta(2) G =", mp.nstr(4*mp.zeta(2)*mp.catalan,18))
# P(D)/ζ(D) table
print("P(2)/ζ(2)=", mp.nstr(P2/mp.zeta(2),18), " P(4)/ζ(4)=", mp.nstr(P4/mp.zeta(4),18), " P(6)/ζ(6)=", mp.nstr(P6/mp.zeta(6),18))
