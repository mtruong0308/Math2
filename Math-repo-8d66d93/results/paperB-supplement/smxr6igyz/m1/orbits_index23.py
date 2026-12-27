#!/usr/bin/env python3
"""W(E8)-orbits on index-2 and index-3 sublattices of E8:
index 2: L = {x : (x,v)=0 mod 2}, v in F2^8 \\ {0};
index 3: L = {x : (x,v)=0 mod 3}, v in F3^8 \\ {0}.
Output orbits_idx23.json
"""
import json, time
from collections import deque

A = [
 [ 2, 0,-1, 0, 0, 0, 0, 0],
 [ 0, 2, 0,-1, 0, 0, 0, 0],
 [-1, 0, 2,-1, 0, 0, 0, 0],
 [ 0,-1,-1, 2,-1, 0, 0, 0],
 [ 0, 0, 0,-1, 2,-1, 0, 0],
 [ 0, 0, 0, 0,-1, 2,-1, 0],
 [ 0, 0, 0, 0, 0,-1, 2,-1],
 [ 0, 0, 0, 0, 0, 0,-1, 2],
]
n = 8
def refl(i):
    M = [[1 if r==c else 0 for c in range(n)] for r in range(n)]
    for j in range(n): M[i][j] -= A[i][j]
    return M
GEN = [refl(i) for i in range(n)]

def act_vec_mod(M, v, p):
    return tuple(sum(M[i][j]*v[j] for j in range(n)) % p for i in range(n))

def gen_basis_lists_mod(p):
    # precompute for each gen images of basis vectors
    return [[act_vec_mod(M, [1 if k==j else 0 for k in range(n)], p) for j in range(n)] for M in GEN]

def apply_fast(basis_imgs, v, p):
    out = [0]*n
    for j, a in enumerate(v):
        if a:
            img = basis_imgs[j]
            for i in range(n):
                out[i] += a*img[i]
    return tuple(x % p for x in out)

for p in [2,3]:
    t=time.time()
    imgs = gen_basis_lists_mod(p)
    # all nonzero vectors mod p; quotient by ±? For p=2, no sign; W contains -1 so orbits on ± same anyway.
    allv = set()
    import itertools
    for v in itertools.product(range(p), repeat=n):
        if any(v):
            allv.add(v)
    print("p",p,"nonzero vectors",len(allv))
    un = set(allv)
    orbs=[]
    while un:
        s=min(un); orb={s}; dq=deque([s]); un.discard(s)
        while dq:
            cur=dq.popleft()
            for bi in imgs:
                nx=apply_fast(bi,cur,p)
                if nx not in orb:
                    orb.add(nx); un.discard(nx); dq.append(nx)
        orbs.append((min(orb), len(orb)))
    print("p",p,"orbits",len(orbs),"sizes",[o[1] for o in orbs],"time",time.time()-t)
    json.dump(orbs, open("orbits_idx%d.json"%p,"w"))
