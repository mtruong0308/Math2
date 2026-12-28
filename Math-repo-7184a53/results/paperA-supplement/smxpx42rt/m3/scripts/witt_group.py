"""Compute a presentation / quotient group of the monoid of isometry classes
|A|<=32 by direct-sum relations A+B = A+B (all products <=32)."""
import sys, pickle, time
sys.path.insert(0,'scripts')
from collections import defaultdict
from metric import MG, canonicalize, isometry_search
from enum_small import all_classes
from primary import to_primary
import sympy as sp
from sympy.matrices.normalforms import hermite_normal_form, smith_normal_form

def key(g): return (g.mods, tuple(sorted(g.value_dist().items())))

classes=[]; index={}
for N in range(1,33):
    for g in all_classes(N):
        g=canonicalize(to_primary(g))
        index[key(g)]=len(classes); classes.append((N,g))

def identify(g):
    g=canonicalize(to_primary(g))
    k=key(g)
    if k in index:
        return index[k]
    # search same order/mods bucket
    for i,(N,h) in enumerate(classes):
        if N==g.size() and h.mods==g.mods and h.value_dist()==g.value_dist():
            if isometry_search(g,h) is not None: return i
    return None

n=len(classes)
rels=set()
t0=time.time()
for i,(Ni,gi) in enumerate(classes):
    for j in range(i,n):
        Nj,gj=classes[j]
        if Ni*Nj>32: continue
        g=gi.orthogonal(gj)
        k=identify(g)
        if k is None:
            print("WARN sum not found",Ni,Nj,g.mods); continue
        row=[0]*n; row[i]+=1; row[j]+=1; row[k]-=1
        if any(row):
            # normalize sign
            first=next(x for x in row if x!=0)
            if first<0: row=[-x for x in row]
            rels.add(tuple(row))
print("relations",len(rels),"time %.1f"%(time.time()-t0))
# HNF of relation lattice
R=sp.Matrix([list(r) for r in rels]).T  # n x m
print("R shape",R.shape)
H=hermite_normal_form(R)
print("H shape",H.shape)
diag=[int(H[i,i]) for i in range(min(H.shape))]
print("H diag",diag[:50],"prod nonzero",__import__('functools').reduce(lambda a,b:a*b,[d for d in diag if d!=0],1))
# SNF of H to get invariant factors
S=smith_normal_form(H)
inv=[abs(int(S[i,i])) for i in range(min(S.shape)) if S[i,i]!=0]
print("invariant factors",inv)
