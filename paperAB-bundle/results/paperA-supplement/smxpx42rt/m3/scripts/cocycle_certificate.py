"""Finite certificate for the cocycle identity (in addition to the general proof).

Exhaustive over all distinct s_min data types of order <=16, and random
triples over the 246 types covering all 260 classes of order <=32.
"""
import sys, random, time
sys.path.insert(0,'scripts')
from collections import Counter
from metric import MG, canonicalize, direct_sum
from enum_small import all_classes
from smin_data import data_of, combine, smin_data

classes=[]
for N in range(1,33):
    for g in all_classes(N):
        g=canonicalize(g); d=data_of(g)
        classes.append((N,g,d,smin_data(d)))

def dkey(d):
    ell=tuple(sorted((p,v) for p,v in d['ell'].items() if v))
    odd=tuple(sorted((p,v) for p,v in d['oddprod'].items() if v))
    return (d['c'],ell,odd,d['hasC1'], d['U2'] if not d['hasC1'] else None, d['N2'], d['Aodd'])

reps={}
small={}
for N,g,d,s in classes:
    k=dkey(d); reps.setdefault(k,d)
    if N<=16: small.setdefault(k,d)
keys=list(reps.keys()); skeys=list(small.keys())
print('classes',len(classes),'types',len(keys),'small types (N<=16)',len(skeys))
smin_cache={}
def S(d):
    k=dkey(d)
    if k not in smin_cache: smin_cache[k]=smin_data(d)
    return smin_cache[k]
def dd(d1,d2):
    return (S(combine(d1,d2))-S(d1)-S(d2))//8
bad=0; cnt=0; t0=time.time()
for i in range(len(skeys)):
    di=small[skeys[i]]
    for j in range(len(skeys)):
        dj=small[skeys[j]]; dij=combine(di,dj); first=dd(di,dj)
        for k in range(len(skeys)):
            dk=small[skeys[k]]
            lhs=first+dd(dij,dk); rhs=dd(dj,dk)+dd(di,combine(dj,dk))
            cnt+=1
            if lhs!=rhs: bad+=1
print('exhaustive small triples',cnt,'failures',bad,'time %.1fs'%(time.time()-t0))
random.seed(42); bad2=0; cnt2=0; t0=time.time()
for _ in range(50000):
    di,dj,dk=(reps[keys[random.randrange(len(keys))]] for _ in range(3))
    if dd(di,dj)+dd(combine(di,dj),dk) != dd(dj,dk)+dd(di,combine(dj,dk)):
        bad2+=1; break
    cnt2+=1
print('random full-type triples',cnt2,'failures',bad2,'time %.1fs'%(time.time()-t0))
