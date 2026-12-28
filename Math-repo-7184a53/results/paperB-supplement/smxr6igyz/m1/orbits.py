#!/usr/bin/env python3
"""Orbits of W(E8) on index-4 sublattices of E8.

Index-4 sublattices L < E8 correspond to:
  (V4 case) 2-dimensional subspaces U of E8/2E8, L = {x : (x,u)=0 mod 2 for u in U};
  (C4 case) primitive vectors v in E8/4E8, L = {x : (x,v)=0 mod 4}.
We compute the W(E8)-orbits by BFS with the 8 simple reflection matrices.

Output: orbits.json with representatives and orbit sizes.
"""
import json, itertools, time
from collections import deque

# E8 Cartan matrix (Sage RootSystem(["E",8]).cartan_matrix())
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

def refl_matrix(i):
    # column j is e_j - A[i][j] e_i
    M = [[1 if r == c else 0 for c in range(n)] for r in range(n)]
    for j in range(n):
        M[i][j] -= A[i][j]
    return M

GEN = [refl_matrix(i) for i in range(n)]

def mat_mod(M, m):
    return [[x % m for x in row] for row in M]

GEN2 = [mat_mod(M, 2) for M in GEN]
GEN4 = [mat_mod(M, 4) for M in GEN]

# ---------- F_2 action on 8-bit masks ----------
def apply2_bit(M, mask):
    out = 0
    # vector bits
    v = [(mask >> j) & 1 for j in range(n)]
    for i in range(n):
        s = 0
        row = M[i]
        for j in range(n):
            if row[j] and v[j]:
                s ^= 1
        if s:
            out |= 1 << i
    return out

# precompute for each generator the image of unit bits, then linear combine
GEN2_BITS = []
for M in GEN2:
    col = 0
    for j in range(n):
        b = apply2_bit(M, 1 << j)
        col |= b << (8*j)  # not used; simpler store list
    GEN2_BITS.append([apply2_bit(M, 1 << j) for j in range(n)])

def apply2(Mbits, mask):
    out = 0
    m = mask
    j = 0
    while m:
        if m & 1:
            out ^= Mbits[j]
        m >>= 1
        j += 1
    return out

def sub_key_from_basis(v1, v2):
    # canonical key of span(v1,v2) over F2: sorted triple of nonzero vectors
    v3 = v1 ^ v2
    return tuple(sorted((v1, v2, v3)))

def apply2_sub(key, Mbits):
    return tuple(sorted(apply2(Mbits, v) for v in key))

def all_f2_subspaces():
    keys = set()
    for v1 in range(1, 256):
        for v2 in range(v1+1, 256):
            if v1 == v2:
                continue
            keys.add(sub_key_from_basis(v1, v2))
    return keys

t0 = time.time()
allsub = all_f2_subspaces()
print("number of 2-subspaces of F2^8:", len(allsub), "time", time.time()-t0)
assert len(allsub) == 10795

unvisited = set(allsub)
orbits2 = []
while unvisited:
    start = min(unvisited)
    orb = {start}
    dq = deque([start])
    unvisited.discard(start)
    while dq:
        cur = dq.popleft()
        for Mb in GEN2_BITS:
            nxt = apply2_sub(cur, Mb)
            if nxt not in orb:
                orb.add(nxt)
                unvisited.discard(nxt)
                dq.append(nxt)
    orbits2.append((min(orb), sorted(orb)))
print("V4 orbits:", len(orbits2), "sizes:", sorted(len(o[1]) for o in orbits2), "time", time.time()-t0)

# ---------- (Z/4)^8 action on primitive vectors ----------
def encode4(vec):
    x = 0
    for i, a in enumerate(vec):
        x |= (a & 3) << (2*i)
    return x

def decode4(x):
    return [(x >> (2*i)) & 3 for i in range(n)]

# precompute generator actions using linearity over Z/4 on 2-bit digits
def apply4_vec(M, vec):
    out = [0]*n
    for i in range(n):
        s = 0
        row = M[i]
        for j in range(n):
            if row[j]:
                s += row[j]*vec[j]
        out[i] = s & 3
    return out

GEN4_BASIS = []
for M in GEN4:
    # image of 4^j? Instead precompute images of unit vectors e_j (with coeff 1)
    GEN4_BASIS.append([apply4_vec(M, [1 if k==j else 0 for k in range(n)]) for j in range(n)])

def apply4_fast(Mbasis, vec):
    out = [0]*n
    for j, a in enumerate(vec):
        if a:
            img = Mbasis[j]
            for i in range(n):
                out[i] += a*img[i]
    return [x & 3 for x in out]

# BFS over primitive vectors (65280 of them)
t1 = time.time()
left = set()
for x in range(4**8):
    vec = decode4(x)
    if any(a & 1 for a in vec):
        left.add(x)
print("primitive vectors mod 4:", len(left))
orbits4 = []
while left:
    start = min(left)
    orb = {start}
    dq = deque([start])
    left.discard(start)
    while dq:
        cur = dq.popleft()
        vec = decode4(cur)
        for Mb in GEN4_BASIS:
            nv = apply4_fast(Mb, vec)
            nxt = encode4(nv)
            if nxt not in orb:
                orb.add(nxt)
                left.discard(nxt)
                dq.append(nxt)
    orbits4.append((min(orb), sorted(orb)))
print("C4 orbits (on vectors):", len(orbits4), "sizes:", sorted(len(o[1]) for o in orbits4), "time", time.time()-t1)

# verify -I in W: each vector orbit should contain -v?
def neg4(x):
    vec = decode4(x)
    return encode4([(-a) & 3 for a in vec])
print("negation closed:", all(neg4(v) in set(o[1]) for o in orbits4 for v in o[1]))

out = {
 "V4": [{"rep": list(rep), "size": len(orb)} for rep, orb in orbits2],
 "C4": [{"rep": rep, "size": len(orb)} for rep, orb in orbits4],
}
with open("orbits.json", "w") as f:
    json.dump(out, f)
print("wrote orbits.json")
