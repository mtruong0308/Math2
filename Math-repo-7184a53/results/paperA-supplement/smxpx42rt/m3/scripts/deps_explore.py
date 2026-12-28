import sys, itertools
sys.path.insert(0,'scripts')
from collections import Counter, defaultdict
from metric import MG, canonicalize, primary_part
from enum_small import all_classes
from smin_data import data_of, combine, smin_data

classes=[]
for N in range(1,33):
    for g in all_classes(N):
        g=canonicalize(g); d=data_of(g); s=smin_data(d)
        L=max([v for v in d['ell'].values()]+[0])
        # bad primes at equality L: if L==s mod8? determine condition
        classes.append((N,g,d,s,L))
print("smin dist",Counter(x[3] for x in classes))
# group by (c,L)
cl=defaultdict(set)
for N,g,d,s,L in classes:
    cl[(d['c'],L)].add(s)
print("(c,L)->s values (non-singleton):")
for k,v in sorted(cl.items()):
    if len(v)>1: print(k,v)
print("all (c,L):", sorted(cl.items()))
# pair d vs tuple (cA,cB,LA,LB,LAB)
by=defaultdict(set); examples={}
for i in range(len(classes)):
    Ni,gi,di,si,Li=classes[i]
    for j in range(i,len(classes)):
        Nj,gj,dj,sj,Lj=classes[j]
        dab=combine(di,dj); sab=smin_data(dab)
        val=(sab-si-sj)//8
        Labs=max([v for v in dab['ell'].values()]+[0])
        key=(di['c'],dj['c'],Li,Lj,Labs)
        by[key].add(val); examples.setdefault((key,val),(Ni,Nj,gi.mods,gi.a,di['ell'],di['oddprod'],di['hasC1'],di['U2'], gj.mods,gj.a,dj['ell'],dj['oddprod'],dj['hasC1'],dj['U2']))
multi=[(k,v) for k,v in by.items() if len(v)>1]
print("tuples (cA,cB,LA,LB,LAB) with multiple d values:",len(multi),"of",len(by))
for k,v in multi[:20]: print(k,v)
# More invariant: include flags whether L equals c mod8? and bad equality status
# define gamma(A) = s(A)-r0(A) in {0,8}? Let's compute "excess" k=(s-c_nonneg)/8
def r0(c,L):
    # trivial group L=0,c=0 ->0
    if L==0 and c==0: return 0
    r=c
    while r<L: r+=8
    # if r==0 and L==0 but nontrivial c=0? L=0 means trivial only? possible nontrivial group with L=0 impossible.
    return r
def badflag(d,s,L):
    # at equality L==c mod8 and s=L+8 means bad
    c=d['c']; r=r0(c,L)
    return 1 if (r==L and s==L+8) else 0
# verify s = r0 or r0+8
for N,g,d,s,L in classes:
    r=r0(d['c'],L)
    assert s in (r,r+8), (N,g.mods,d['c'],L,r,s)
# pair d vs full summary (cA,cB,LA,LB,LAB,badA,badB,badAB)
by2=defaultdict(set)
for i in range(len(classes)):
    Ni,gi,di,si,Li=classes[i]
    bi=badflag(di,si,Li)
    for j in range(i,len(classes)):
        Nj,gj,dj,sj,Lj=classes[j]; bj=badflag(dj,sj,Lj)
        dab=combine(di,dj); sab=smin_data(dab)
        val=(sab-si-sj)//8
        Labs=max([v for v in dab['ell'].values()]+[0])
        bab=badflag(dab,sab,Labs)
        key=(di['c'],dj['c'],Li,Lj,Labs,bi,bj,bab)
        by2[key].add(val)
print("with bad flags multiple d:",sum(1 for v in by2.values() if len(v)>1),"of",len(by2))
for k,v in by2.items():
    if len(v)>1: print("MULTI",k,v)
# distribution of bad flags
print("badflag dist",Counter(badflag(d,s,L) for N,g,d,s,L in classes))
# Which classes bad?
for N,g,d,s,L in classes:
    if badflag(d,s,L):
        print("BAD",N,g.mods,"c",d['c'],"L",L,"ell",d['ell'],"oddprod",d['oddprod'],"hasC1",d['hasC1'],"U2",d['U2'],"s",s)
