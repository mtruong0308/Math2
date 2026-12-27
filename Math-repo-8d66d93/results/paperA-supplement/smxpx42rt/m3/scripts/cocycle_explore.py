import sys, itertools, time
sys.path.insert(0,'scripts')
from collections import Counter, defaultdict
from metric import MG, canonicalize, primary_part, direct_sum
from enum_small import all_classes
from smin_data import data_of, combine, smin_data

classes=[]
for N in range(1,33):
    for g in all_classes(N):
        g=canonicalize(g)
        d=data_of(g)
        s=smin_data(d)
        classes.append((N,g,d,s))

def dkey(d):
    return (d['c'], tuple(sorted(d['ell'].items())), tuple(sorted(d['oddprod'].items())),
            d['hasC1'], d['U2'] if not d['hasC1'] else None, d['N2'], d['Aodd'])

keys=defaultdict(list)
for N,g,d,s in classes:
    keys[dkey(d)].append((N,g,s))
print("distinct data keys:", len(keys), "of", len(classes))
print("key size distribution", Counter(len(v) for v in keys.values()))
# distinct signatures (c,ell,oddprod,hasc1,u2) dropping orders?
sig=defaultdict(list)
for N,g,d,s in classes:
    sig[(d['c'],tuple(sorted(d['ell'].items())),tuple(sorted(d['oddprod'].items())),d['hasC1'],d['U2'] if not d['hasC1'] else None)].append((N,g,s))
print("distinct invariants without orders:",len(sig))

# representative data per key
reps=[]
for k,v in keys.items():
    N,g,s=v[0]
    d=data_of(g)
    reps.append((k,d,s,N,g))
print("reps",len(reps))

def sm(d):
    return smin_data(d)

# check combine associativity/data key consistency for pairs where order <=128 maybe
import random
random.seed(0)
bad=0
for _ in range(200):
    i,j=random.randrange(len(classes)),random.randrange(len(classes))
    Ni,gi,di,si=classes[i]; Nj,gj,dj,sj=classes[j]
    if Ni*Nj>128: continue
    dc=combine(di,dj)
    gd=canonicalize(direct_sum([gi,gj]))
    dd=data_of(gd)
    if dkey(dc)!=dkey(dd):
        bad+=1
        print("DATA MISMATCH", Ni,Nj, gi.mods, gj.mods)
        print(dkey(dc)); print(dkey(dd)); break
print("combine vs direct mismatches:",bad)

# pair stats on distinct data reps AND all classes
pair_d=defaultdict(list)
for i in range(len(classes)):
    Ni,gi,di,si=classes[i]
    for j in range(i,len(classes)):
        Nj,gj,dj,sj=classes[j]
        sab=sm(combine(di,dj))
        val=(sab-si-sj)//8
        assert (sab-si-sj)%8==0
        pair_d[val].append((i,j))
print("pair d dist all classes:", {k:len(v) for k,v in sorted(pair_d.items())})

# exhaustive triples on distinct data reps, but use all 260? first reps
R=len(reps)
print("testing triples on",R,"distinct data types...")
# Precompute D matrix for data sums
t0=time.time()
def key_from_data(d): return dkey(d)
# map data key -> index
idx={reps[i][0]:i for i in range(R)}
# precompute combine for pairs and smin
D=[[0]*R for _ in range(R)]
for i in range(R):
    di=reps[i][1]
    for j in range(i,R):
        dj=reps[j][1]
        dc=combine(di,dj)
        k=dkey(dc)
        val=(smin_data(dc)-reps[i][2]-reps[j][2])//8
        D[i][j]=D[j][i]=val
print("D computed in %.2fs"%(time.time()-t0), "dist values",Counter(x for row in D for x in row))
# But d(A+B,C) requires smin(A+B) and data of A+B; we know D only gives d, and cocycle identity uses d(A,B)+d(A+B,C)-...
# Need d of sum type with C. Since d(A+B,C) depends only on data key of A+B, compute combined data and look up D by key index.
# precompute combined key index for pairs: may not be in reps (order up to 1024); build cache
comb_cache={}
def comb_key(i,j):
    if i>j: i,j=j,i
    key=(i,j)
    if key in comb_cache: return comb_cache[key]
    dc=combine(reps[i][1],reps[j][1])
    comb_cache[key]=dc
    return dc
def smin_of_key(k):
    # compute directly
    return smin_data(k)
# Precompute d for all pair-of-pair combinations lazily
d_cache={}
def d_of_data(d1,d2,s1=None,s2=None,s12=None):
    # canonical tuple key
    pass
# Instead precompute all possible sum data keys among triples and d values
# Let's test loops with smin_data caching by dkey
smin_cache={}
def S(d):
    k=dkey(d)
    if k in smin_cache: return smin_cache[k]
    v=smin_data(d); smin_cache[k]=v; return v
def dd(d1,d2):
    return (S(combine(d1,d2))-S(d1)-S(d2))//8
bad=0; cnt=0
t0=time.time()
for i in range(R):
    di=reps[i][1]
    for j in range(R):
        dj=reps[j][1]
        dij=combine(di,dj)
        lhs1=dd(di,dj)
        for k in range(R):
            dk=reps[k][1]
            lhs=lhs1+dd(dij,dk)
            rhs=dd(dj,dk)+dd(di,combine(dj,dk))
            cnt+=1
            if lhs!=rhs:
                bad+=1
                if bad<=5:
                    print("COCYCLE FAIL", reps[i][0], reps[j][0], reps[k][0], lhs, rhs)
print("triples tested",cnt,"failures",bad,"time %.1fs"%(time.time()-t0))
