import sys,itertools,pickle
sys.path.insert(0,'../../../.ultramath/smxplacod/m4')
from metric import MG,canonicalize,find_anti_isometry,isometry_search
from math import gcd,isqrt
# class C1(1)^2 + C1(3)^2
g=canonicalize(MG.from_blocks([('C',1,1),('C',1,1),('C',1,3),('C',1,3)]))
print("mods",g.mods,"a",g.a,"c",g.c,"cval",g.gauss_c()[0],"size",g.size())
elems=list(g.elem()); mods=g.mods
def apply(sig,x): return tuple(sum(x[i]*sig[i][k] for i in range(g.r))%mods[k] for k in range(g.r))
# enumerate all automorphisms and anti-automorphisms by hom images
cand=[]
for i,n in enumerate(mods):
    ranges=[]
    for m in mods:
        step=m//gcd(m,n); ranges.append(range(0,m,step))
    cand.append(list(itertools.product(*ranges)))
auts=[]; antis=[]
for imgs in itertools.product(*cand):
    img={apply(imgs,x) for x in elems}
    if len(img)!=len(elems): continue
    auts.append(imgs)
    if all(g.q(apply(imgs,x))==(-g.q(x))%1 for x in elems): antis.append(imgs)
print("|Aut|",len(auts),"|Anti|",len(antis))
# Lagrangians order4
zero=tuple(0 for _ in mods)
# brute force subgroups order4 among elements
iso=[x for x in elems if g.q(x)==0]
subs=set()
for a in iso:
    for b in iso:
        H={zero, a, b, tuple((a[i]+b[i])%mods[i] for i in range(g.r))}
        if len(H)==4 and all(g.q(x)==0 for x in H):
            subs.add(frozenset(H))
print("num Lagrangians",len(subs))
for L in sorted(subs,key=lambda H: sorted(H)):
    Llist=sorted(L)
    restr=set()
    imgs=[]
    for sig in antis:
        if all(apply(sig,x) in L for x in L):
            mp=tuple(apply(sig,x) for x in Llist)
            restr.add(mp); imgs.append((sig,mp))
    # Aut(L)
    add={(x,y):tuple((x[i]+y[i])%mods[i] for i in range(g.r)) for x in Llist for y in Llist}
    perms=[]
    for perm in itertools.permutations(Llist):
        mp=dict(zip(Llist,perm))
        if mp[zero]!=zero: continue
        if all(mp[add[(x,y)]]==tuple((mp[x][i]+mp[y][i])%mods[i] for i in range(g.r)) for x in Llist for y in Llist):
            perms.append(tuple(mp[x] for x in Llist))
    print("L=",Llist,"|restr|",len(restr),"|AutL|",len(perms),"FAIL" if len(restr)<len(perms) else "ok")
    if len(restr)<len(perms):
        # print which anti maps and restrictions
        for sig,mp in imgs: print("   anti",sig,"restr",mp)
