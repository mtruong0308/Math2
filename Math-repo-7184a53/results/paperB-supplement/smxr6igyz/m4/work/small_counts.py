from itertools import product
# S3 multiplication as permutations of (0,1,2)
def comp(p,q): return tuple(p[q[i]] for i in range(3))
perms=list(__import__('itertools').permutations(range(3)))
idp=(0,1,2)
inv=[p for p in perms if comp(p,p)==idp]
pairs=[(x,y) for x in inv for y in inv if comp(x,y)==comp(y,x)]
print('S3 involutions incl id:', len(inv))
print('Hom(V4,S3) size:', len(pairs))
# conjugacy orbits under S3
def invp(p):
    r=[0]*3
    for i,v in enumerate(p): r[v]=i
    return tuple(r)
seen=set(); orbs=[]
for p in pairs:
    if p in seen: continue
    stack=[p]; seen.add(p); orb=[]
    while stack:
        x,y=stack.pop(); orb.append((x,y))
        for g in perms:
            gi=invp(g)
            nx=tuple(g[x[gi[i]]] for i in range(3))
            ny=tuple(g[y[gi[i]]] for i in range(3))
            q=(nx,ny)
            if q not in seen: seen.add(q); stack.append(q)
    orbs.append(len(orb))
print('S3 orbits on Hom(V4,S3):', len(orbs), sorted(orbs))
