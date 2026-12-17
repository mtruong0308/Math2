"""Pair/triple statistics for d(A,B)=(s_min(A+B)-s_min(A)-s_min(B))/8 on
classes |A|<=32 (and selected larger), using data-based s_min."""
import sys, random, time
sys.path.insert(0,'scripts')
from collections import Counter, defaultdict
from metric import canonicalize
from enum_small import all_classes
from smin_data import data_of, combine, smin_data

classes=[]
for N in range(1,33):
    for g in all_classes(N):
        g=canonicalize(g)
        d=data_of(g)
        classes.append((N,g,d,smin_data(d)))

print("num classes",len(classes))
# pair stats
t0=time.time()
dvals=Counter(); byc=defaultdict(Counter)
examples=defaultdict(list)
for i in range(len(classes)):
    Ni,gi,di,si=classes[i]
    for j in range(i,len(classes)):
        Nj,gj,dj,sj=classes[j]
        d=combine(di,dj)
        sab=smin_data(d)
        val=(sab-si-sj)//8
        assert (sab-si-sj)%8==0
        dvals[val]+=1
        byc[(di['c'],dj['c'])][val]+=1
        if len(examples[val])<5:
            examples[val].append((Ni,Nj,gi.mods,gi.a,gi.c,gj.mods,gj.a,gj.c,si,sj,sab))
print("d distribution over unordered pairs:",dict(sorted(dvals.items())),"time %.1f"%(time.time()-t0))
for val in sorted(examples):
    print("example d=%d:"%val, examples[val][0])
# additivity count
tot=sum(dvals.values()); add=sum(v for k,v in dvals.items() if k==0)
print("additive pairs:",add,"/",tot,"=%.3f"%(add/tot))
# max/min d
print("d min",min(dvals),"max",max(dvals))
# find pairs with d=0 vs c sum
# check symmetry trivial; cocycle identity on random triples
random.seed(1)
bad=0
for _ in range(20000):
    i,j,k=random.randrange(len(classes)),random.randrange(len(classes)),random.randrange(len(classes))
    di,dj,dk=classes[i][2],classes[j][2],classes[k][2]
    def dd(a,b):
        return (smin_data(combine(a,b))-smin_data(a)-smin_data(b))//8
    lhs=dd(di,dj)+dd(combine(di,dj),dk)
    rhs=dd(dj,dk)+dd(di,combine(dj,dk))
    if lhs!=rhs:
        bad+=1; print("COCYCLE FAIL",i,j,k,lhs,rhs); break
print("cocycle identity failures in 20000 random triples:",bad)
# exhaustive triples on classes N<=8 (small subset)
small=[x for x in classes if x[0]<=8]
bad2=0; cnt=0
for i in range(len(small)):
    for j in range(len(small)):
        for k in range(len(small)):
            di,dj,dk=small[i][2],small[j][2],small[k][2]
            lhs=(smin_data(combine(combine(di,dj),dk))-smin_data(combine(di,dj))-smin_data(dk))//8
            # directly compute d sums
            def dd(a,b): return (smin_data(combine(a,b))-smin_data(a)-smin_data(b))//8
            if dd(di,dj)+dd(combine(di,dj),dk) != dd(dj,dk)+dd(di,combine(dj,dk)):
                bad2+=1
print("exhaustive triples |A|<=8:",len(small)**3,"done; failures",bad2)
