from sage.all import *
import time
A = matrix(ZZ, CartanMatrix(['E',6]))
def refl_mats(A):
    n=A.nrows(); gens=[]
    for i in range(n):
        M = identity_matrix(ZZ,n); M[i,i] = -1
        for j in range(n):
            if j!=i: M[i,j] = -A[i,j]
        gens.append(M)
    return gens
gens = refl_mats(A)
R = RootSystem(['E',6]).root_lattice()
roots = [vector(ZZ, list(r.to_vector())) for r in R.roots()]
root_idx = {tuple(r): i for i,r in enumerate(roots)}
def perm(M):
    imgs=[root_idx[tuple(M*r)] for r in roots]
    return Permutation([x+1 for x in imgs])
gz = [perm(g) for g in gens]
G = PermutationGroup(gz)
assert G.order()==51840
L = list(G)
# 0-based tuples
elems = [tuple(p(i)-1 for i in range(1,73)) for p in L]
n=72
idp = tuple(range(n))
assert len(set(elems))==51840
def comp(x,y): return tuple(x[y[i]] for i in range(n))
def inv(x):
    r=[0]*n
    for i,v in enumerate(x): r[v]=i
    return tuple(r)
invs = [e for e in elems if comp(e,e)==idp]
print('num involutions incl id', len(invs))
# commuting pairs
invs_set=set(invs)
# for each x compute centralizer involutions by checking commute
pairs=[]
for x in invs:
    xinv=inv(x)
    for y in invs:
        if comp(x,y)==comp(y,x):
            pairs.append((x,y))
print('num commuting ordered pairs', len(pairs))
print('classical Hom(V4) formula check: expected =?')
# orbits under conjugation
gens0 = [tuple(g(i)-1 for i in range(1,73)) for g in gz]
gen_invs = [inv(g) for g in gens0]
seen=set(); orbits=[]
for p in pairs:
    if p in seen: continue
    stack=[p]; seen.add(p); orb=[]
    while stack:
        x,y=stack.pop(); orb.append((x,y))
        for g,gi in zip(gens0,gen_invs):
            gxgi=tuple(g[x[gi[i]]] for i in range(n))
            gygI=tuple(g[y[gi[i]]] for i in range(n))
            np=(gxgi,gygI)
            if np not in seen:
                seen.add(np); stack.append(np)
    orbits.append(len(orb))
print('num conjugacy classes of Hom(V4,W(E6))', len(orbits))
from collections import Counter
print('orbit sizes distribution', sorted(Counter(orbits).items()))
print('sum', sum(orbits))
