from sage.all import *
import pickle, time

with open('rank14_classes.pkl','rb') as f:
    data = pickle.load(f)
print('num classes', len(data))
for idx,(G,aut) in enumerate(data):
    n = G.nrows()
    Q = QuadraticForm(ZZ, G)
    print('='*60)
    print('class', idx, 'rank', n, 'detG', G.det(), 'aut', aut, 'Q.det', Q.det())
    t=time.time()
    sv = Q.short_vector_list_up_to_length(2)
    roots = [vector(ZZ, v) for v in sv[1]] if len(sv)>1 else []
    print('num roots (Q=1):', len(roots), 'time', time.time()-t)
    # connected components under inner product != 0
    # use Gram G as inner product (since Q(v)=1/2 v^T G v, polar is v^T G w? b(v,w)=Q(v+w)-Q(v)-Q(w)= v^T G w)
    # For roots, b = inner product in lattice; roots have (r,r)=2. Adjacent if b=±1.
    N = len(roots)
    if N==0:
        print('no roots')
        continue
    # use union-find on pairs with inner product != 0
    parent = list(range(N))
    def find(x):
        while parent[x]!=x:
            parent[x]=parent[parent[x]]; x=parent[x]
        return x
    def union(a,b):
        ra,rb=find(a),find(b)
        if ra!=rb: parent[rb]=ra
    # compute pairings; N up to maybe 500 -> 250k pairs okay
    Rmat = matrix(ZZ, roots)  # rows roots
    Inn = Rmat * G * Rmat.transpose()
    for i in range(N):
        for j in range(i+1,N):
            if Inn[i,j] != 0:
                union(i,j)
    comps = {}
    for i in range(N):
        comps.setdefault(find(i), []).append(i)
    print('num root components:', len(comps), 'sizes:', sorted([len(v) for v in comps.values()], reverse=True))
    # For each component, determine rank and type from Cartan matrix of simple roots
    # Find simple roots: choose a base by greedy from positive system using a linear functional? Easier: use root lattice and classify component by root count/rank.
    # Compute rank of span of roots over Q
    for ci,(key, inds) in enumerate(sorted(comps.items(), key=lambda kv: -len(kv[1]))):
        sub = Rmat[inds,:]
        rk = sub.rank()
        # classify by number of roots, rank: ADE data
        print('  comp', ci, 'roots', len(inds), 'rank', rk)
        # identify type by root count/rank
        # A_k roots k(k+1), rank k; D_k roots 2k(k-1), rank k; E6 72 rank6, E7 126 rank7, E8 240 rank8
        typ = None
        for k in range(1,20):
            if len(inds)==k*(k+1) and rk==k: typ=f'A{k}'
            if len(inds)==2*k*(k-1) and rk==k: typ=f'D{k}'
        if len(inds)==72 and rk==6: typ='E6'
        if len(inds)==126 and rk==7: typ='E7'
        if len(inds)==240 and rk==8: typ='E8'
        print('    type guess:', typ)
    # record
