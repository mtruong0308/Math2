import sys,itertools,pickle
sys.path.insert(0,'../../../.ultramath/smxplacod/m4')
from enum_small import all_classes
from metric import MG,canonicalize,find_anti_isometry
from math import isqrt,gcd
def apply(g,sig,x): return tuple(sum(x[i]*sig[i][k] for i in range(g.r))%g.mods[k] for k in range(g.r))
# simple generic brute force for order<=16
def all_hom_bijections(g, anti=False):
    elems=list(g.elem()); cand=[]
    for i,n in enumerate(g.mods):
        ranges=[]
        for m in g.mods:
            step=m//gcd(m,n); ranges.append(range(0,m,step))
        cand.append(list(itertools.product(*ranges)))
    res=[]
    for imgs in itertools.product(*cand):
        img={tuple(sum(x[i]*imgs[i][k] for i in range(g.r))%g.mods[k] for k in range(g.r)) for x in elems}
        if len(img)!=g.size(): continue
        if anti:
            if not all(g.q(tuple(sum(x[i]*imgs[i][k] for i in range(g.r))%g.mods[k] for k in range(g.r)))==(-g.q(x))%1 for x in elems): continue
        res.append(tuple(imgs))
    return res
cls=all_classes(9)
print("order9 classes",len(cls))
for g in cls:
    g=canonicalize(g); elems=list(g.elem()); target=isqrt(9)
    # all subgroups order3
    subs=[]
    zero=tuple(0 for _ in g.mods)
    for x in elems:
        if x==zero: continue
        H={zero,x,tuple((2*x[i])%g.mods[i] for i in range(g.r))}
        if len(H)==3 and all(g.q(y)==0 for y in H) and frozenset(H) not in [frozenset(s) for s in subs]: subs.append(H)
    if not subs: print("no Lagr",g.mods,g.a,g.c,"c",g.gauss_c()[0]); continue
    antis=all_hom_bijections(g,anti=True)
    print("class",g.mods,g.a,g.c,"c",g.gauss_c()[0],"antis",len(antis),"#Lagr",len(subs))
    for L in subs:
        Llist=sorted(L)
        restr=set()
        for sig in antis:
            if all(apply(g,sig,x) in L for x in L):
                restr.add(tuple(apply(g,sig,x) for x in Llist))
        add={(x,y):tuple((x[i]+y[i])%g.mods[i] for i in range(g.r)) for x in Llist for y in Llist}
        perms=[]
        for perm in itertools.permutations(Llist):
            mp=dict(zip(Llist,perm))
            if mp[zero]!=zero: continue
            if all(mp[add[(x,y)]]==tuple((mp[x][i]+mp[y][i])%g.mods[i] for i in range(g.r)) for x in Llist for y in Llist):
                perms.append(tuple(mp[x] for x in Llist))
        print("  L",Llist,"restr",len(restr),"AutL",len(perms),"FAIL" if len(restr)<len(perms) else "ok")
