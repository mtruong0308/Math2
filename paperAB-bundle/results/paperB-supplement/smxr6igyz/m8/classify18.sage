from sage.all import *
import json
from collections import Counter, defaultdict

data = json.load(open('explore18c_state.json'))
print('num classes', len(data))

def root_components(G):
    Q = QuadraticForm(ZZ,G)
    sv = Q.short_vector_list_up_to_length(2)
    roots = [vector(ZZ,v) for v in sv[1]]
    N = len(roots)
    if N==0: return [], [], 0
    # adjacency nonzero inner product
    adj = [[] for _ in range(N)]
    # compute gram of roots
    R = matrix(ZZ, roots)
    Inn = R*G*R.transpose()
    for i in range(N):
        for j in range(i+1,N):
            if Inn[i,j] != 0:
                adj[i].append(j); adj[j].append(i)
    seen = [False]*N
    comps=[]
    for i in range(N):
        if seen[i]: continue
        stack=[i]; seen[i]=True; inds=[]
        while stack:
            u=stack.pop(); inds.append(u)
            for v in adj[u]:
                if not seen[v]: seen[v]=True; stack.append(v)
        comps.append(inds)
    out=[]
    rk_tot=0
    for inds in comps:
        sub = R[inds,:]
        rk = sub.rank()
        n = len(inds)
        typ=None
        if n == rk*(rk+1): typ=f'A{rk}'
        elif n == 2*rk*(rk-1): typ=f'D{rk}'
        elif n==72 and rk==6: typ='E6'
        elif n==126 and rk==7: typ='E7'
        elif n==240 and rk==8: typ='E8'
        else: typ=f'?{n}/{rk}'
        out.append((typ,rk,n))
        rk_tot += rk
    out.sort(key=lambda x:(-x[1], x[0]))
    return out, roots, rk_tot

def discr_q(G):
    # q distribution of A_L = L^v/L: use Sage IntegralLattice
    L = IntegralLattice(G)
    D = L.discriminant_group()
    inv = tuple(int(x) for x in D.invariants())
    vals = Counter()
    Ginv = G.change_ring(QQ).inverse()
    for x in D:
        v = vector(QQ, x.lift())
        q = (v*Ginv*v)/2
        vals[QQ(q) % 1] += 1
    return inv, vals

for idx,d in enumerate(data):
    G = matrix(ZZ, d['gram'])
    Q = QuadraticForm(ZZ,G)
    inv, qd = discr_q(G)
    comps, roots, rk = root_components(G)
    print(f'--- class {idx+1}: aut={d["aut"]} inv3={d["inv"]} det={G.det()} root_rank={rk} #roots={len(roots)}')
    print('   root system:', comps)
    print('   discr invariants:', inv, 'qdist:', dict(qd))
    # also genus
