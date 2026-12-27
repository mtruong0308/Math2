"""s_min for orders 49, 64, 81, 121, 125 (and 1..32 check) using exact formula."""
import sys, json, time
sys.path.insert(0,'scripts')
from collections import Counter
from metric import MG, canonicalize, primary_part, isometry_search
from enum_small import all_classes
from blocks2 import reps_2power, key_of
from smin_nikulin import U2_from_multiset, has_C1
from smin_certificate import smin_formula, has_C1_split, U2_intrinsic
from fractions import Fraction
from math import gcd

def factor(n):
    f={}; d=2
    while d*d<=n:
        while n%d==0: f[d]=f.get(d,0)+1; n//=d
        d+=1 if d==2 else 2
    if n>1: f[n]=f.get(n,0)+1
    return f

def legendre(a,p):
    a%=p
    if a==0: return 0
    return 1 if pow(a,(p-1)//2,p)==1 else -1

def odd_blocks(gp,p):
    out=[]
    for i,n in enumerate(gp.mods):
        k=0; m=n
        while m%p==0: m//=p; k+=1
        assert m==1
        ai=gp.a[i]; assert ai % n == 0
        out.append((k,(ai//n)%p))
    return out

def smin_with_mlist(g, mlist=None):
    N=g.size()
    if N==1: return 0,dict(c=0,L=0,ell={},bad=[])
    c=g.gauss_c()[0]%8
    fac=factor(N)
    ell={p:len(primary_part(g,p).mods) for p in fac}
    L=max(ell.values())
    r0=c
    while r0<L: r0+=8
    bad=[]; ok=True
    for p,e in fac.items():
        if r0!=ell[p]: continue
        gp=primary_part(g,p)
        if p==2:
            hasc=None
            if mlist is not None:
                hasc=any(has_C1(m) for m in mlist)
            intr=has_C1_split(gp)
            assert hasc is None or hasc==intr, (g.mods,g.a,hasc,intr)
            if intr: continue
            if mlist is not None:
                Us=set(U2_from_multiset(m) for m in mlist if not has_C1(m))
                assert len(Us)==1, (g.mods,g.a,Us)
                U=next(iter(Us))
            else:
                U=U2_intrinsic(gp)
            Aodd=N
            while Aodd%2==0: Aodd//=2
            if not (Aodd%8==U%8 or Aodd%8==(-U)%8):
                ok=False; bad.append((2,Aodd%8,U))
        else:
            prod=1
            for k,u in odd_blocks(gp,p): prod=(prod*2*u)%p
            Np=N
            while Np%p==0: Np//=p
            lhs=legendre(Np%p,p); rhs=legendre(prod%p,p)
            if lhs!=rhs: ok=False; bad.append((p,lhs,rhs))
    s=r0 if ok else r0+8
    return s,dict(c=c,L=L,ell=ell,r0=r0,bad=bad)

rows=[]
for N in [49,81,121,125]:
    for g in all_classes(N):
        g=canonicalize(g); s,info=smin_with_mlist(g)
        rows.append((N,g,info,s))
    print('N',N,'classes',len(rows), flush=True)
# order 64 pure 2-group
reps,mlist,nms=reps_2power(6)
for g,ms in zip(reps,mlist):
    g=canonicalize(g); s,info=smin_with_mlist(g,ms)
    rows.append((64,g,info,s))
print('N 64 classes',len(reps), flush=True)
# summarize
from collections import defaultdict
byN=defaultdict(Counter)
for N,g,info,s in rows: byN[N][s]+=1
for N in sorted(byN): print(N,dict(sorted(byN[N].items())))
print('order64 smin dist',dict(sorted(Counter(s for N,g,i,s in rows if N==64).items())))
print('order81 smin dist',dict(sorted(Counter(s for N,g,i,s in rows if N==81).items())))
# bad classes
for N,g,info,s in rows:
    if s!=info['r0']:
        print('BAD',N,g.mods,g.a,'c',info['c'],'L',info['L'],'s',s,info['bad'])
json.dump([{'N':N,'mods':list(g.mods),'a':list(g.a),'c_ab':[[list(k),v] for k,v in g.c.items()],'smin':s,'c':info['c'],'L':info['L'],'r0':info['r0'],'ell':{str(k):v for k,v in info['ell'].items()},'bad':repr(info['bad'])} for N,g,info,s in rows], open('work/smin_extended.json','w'),indent=0)
