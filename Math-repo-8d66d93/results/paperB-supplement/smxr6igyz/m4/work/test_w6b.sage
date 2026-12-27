from sage.all import *
import time
A = matrix(ZZ, CartanMatrix(['E',6]))
def refl_mats(A):
    n=A.nrows(); gens=[]
    for i in range(n):
        M = identity_matrix(ZZ,n)
        M[i,i] = -1
        for j in range(n):
            if j!=i: M[i,j] = -A[i,j]
        gens.append(M)
    return gens
gens = refl_mats(A)
print('squares ok', all(g*g==identity_matrix(ZZ,6) for g in gens))
R = RootSystem(['E',6]).root_lattice()
roots = [vector(ZZ, list(r.to_vector())) for r in R.roots()]
print('num roots', len(roots), 'first', roots[0], 'norm check', (roots[0].row()*A*roots[0].column()))
root_idx = {tuple(r): i for i,r in enumerate(roots)}
def perm(M):
    imgs=[]
    for r in roots:
        v = M*r
        imgs.append(root_idx[tuple(v)]+1)
    return Permutation(imgs)
perms=[perm(g) for g in gens]
G = PermutationGroup(perms)
print('perm group order', G.order())
t=time.time(); L=list(G); print('list len', len(L), 'time', time.time()-t)
elems = [tuple(p(i) for i in range(1,73)) for p in L]
idp = tuple(range(1,73))
inv = [e for e in elems if all(e[e[i]-1]==i for i in range(1,73))]
print('involutions incl id', len(inv))
cnt=0
for x in inv:
    for y in inv:
        z = tuple(x[y[x[i-1]-1]-1] for i in range(1,73))
        if z == y: cnt+=1
print('commuting ordered pairs involutions', cnt)
# conjugacy classes of Hom(V4): orbits under conjugation by G on pairs (x,y)
# represent pair as (x,y); action g: (gxg^-1, gyg^-1)
pairs=[]
for x in inv:
    for y in inv:
        z = tuple(x[y[x[i-1]-1]-1] for i in range(1,73))
        if z == y: pairs.append((x,y))
print('num pairs', len(pairs), 'expected', cnt)
pairs_set=set(pairs)
# orbit count via union-find/BFS
seen=set(); orbits=[]
# use only generators for conjugation
gens_perm = [tuple(g(i) for i in range(1,73)) for g in perms]
for p in pairs:
    if p in seen: continue
    stack=[p]; seen.add(p); orb=[]
    while stack:
        x,y = stack.pop(); orb.append((x,y))
        for g in gens_perm:
            # g^-1
            ginv=[0]*73
            for i in range(1,73): ginv[g[i-1]]=i
            gxgi = tuple(g[x[ginv[i]-1]-1] for i in range(1,73))
            gygI = tuple(g[y[ginv[i]-1]-1] for i in range(1,73))
            np=(gxgi,gygI)
            if np not in seen:
                seen.add(np); stack.append(np)
    orbits.append(len(orb))
print('num orbits', len(orbits), 'sizes', sorted(orbits))
