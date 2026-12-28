"""Validate Nikulin s_min predictions against direct exhaustive enumeration
of positive definite even lattices of rank <=4 and determinant D<=32."""
import sys, time
sys.path.insert(0,'scripts')
from collections import defaultdict, Counter
from fractions import Fraction
from metric import MG, canonicalize, isometry_search
from enum_small import all_classes
from lattice_enum import even_forms, det_int
from discform import disc_form
from smin_nikulin import smin
from primary import to_primary

def key(g):
    return (g.mods, tuple(sorted(g.value_dist().items())))

classes = {}
for N in range(1,33):
    for g in all_classes(N):
        g=canonicalize(to_primary(g))
        classes.setdefault(N,{})[key(g)] = g

def identify(g):
    g = canonicalize(to_primary(g))
    N=g.size()
    k=key(g)
    d=classes.get(N,{})
    if k in d:
        h=d[k]
        if isometry_search(g,h) is not None:
            return h
    for h in d.values():
        if h.mods==g.mods and isometry_search(g,h) is not None:
            return h
    return None

realised = defaultdict(set)
warnings=0
for r in range(0,5):
    t0=time.time()
    found=set()
    for D in range(1,33):
        if r==0:
            forms=[[]] if D==1 else []
        else:
            forms = even_forms(r,D)
        for G in forms:
            if G==[]:
                g=MG((),())
                h=identify(g)
                if h is not None: found.add(key(h))
                continue
            g=disc_form(G)
            h=identify(g)
            if h is None:
                warnings+=1
                if warnings<=5: print("WARNING not in census", r,D,g.mods,g.a,g.c)
                continue
            found.add(key(h))
    realised[r]=found
    print("rank",r,"distinct classes realised:",len(found),"time %.2f"%(time.time()-t0), flush=True)

# Compare
bad=[]
for N in range(1,33):
    for k,g in classes[N].items():
        s=smin(g)
        first=None
        for r in range(0,5):
            if k in realised[r]:
                first=r; break
        if s<=4:
            if first != s:
                bad.append((N,g.mods,g.a,g.c,"smin",s,"first_enum",first))
        else:
            if first is not None:
                bad.append((N,g.mods,g.a,g.c,"smin",s,"first_enum",first,"CONTRADICTION"))
print("warnings",warnings,"mismatches:",len(bad))
for b in bad[:30]: print(b)
bad2=[]
allkey={k:(N,g) for N,d in classes.items() for k,g in d.items()}
for r in range(0,5):
    for k in realised[r]:
        N,g=allkey[k]
        if smin(g) > r:
            bad2.append((r,g.mods,g.a,g.c,smin(g)))
print("enumerated classes with smin>r:",len(bad2))
for b in bad2[:10]: print(b)
