import sys, itertools, heapq
sys.path.insert(0,'.')
from lattice import lattice_mg, signature
from metric import MG

def bareiss_det(G):
    n=len(G)
    A=[[int(x) for x in row] for row in G]
    sign=1
    prev=1
    for k in range(n-1):
        if A[k][k]==0:
            piv=None
            for i in range(k+1,n):
                if A[i][k]!=0: piv=i; break
            if piv is None: return 0
            A[k],A[piv]=A[piv],A[k]; sign=-sign
        for i in range(k+1,n):
            for j in range(k+1,n):
                A[i][j]=(A[i][j]*A[k][k]-A[i][k]*A[k][j])//prev
        prev=A[k][k]
    return sign*A[n-1][n-1]

def trees(n):
    if n==1:
        yield []; return
    if n==2:
        yield [(0,1)]; return
    for seq in itertools.product(range(n), repeat=n-2):
        deg=[1]*n
        for x in seq: deg[x]+=1
        edges=[]; seq=list(seq)
        leaves=[i for i in range(n) if deg[i]==1]
        heapq.heapify(leaves)
        for x in seq:
            leaf=heapq.heappop(leaves)
            edges.append((leaf,x)); deg[leaf]-=1; deg[x]-=1
            if deg[x]==1: heapq.heappush(leaves,x)
        u=heapq.heappop(leaves); v=heapq.heappop(leaves)
        edges.append((u,v))
        yield edges

def targets_all():
    T={}
    for r in range(1,9):
        for t in [1,3,5,7]:
            if r==1 and t not in (1,3): continue
            T[('C',r,t)]=MG.from_blocks([('C',r,t)])
    for r in range(1,5):
        T[('E',r)]=MG.from_blocks([('E',r)])
        T[('F',r)]=MG.from_blocks([('F',r)])
    return T
T = targets_all()

def canon(mg):
    return (mg.mods, tuple(sorted(mg.value_dist().items())))

found={}
for n in range(2,7):
    cnt=0
    for edges in trees(n):
        for signs in itertools.product([1,-1], repeat=len(edges)):
            G=[[2 if i==j else 0 for j in range(n)] for i in range(n)]
            for (i,j),s in zip(edges,signs):
                G[i][j]=s; G[j][i]=s
            d=bareiss_det(G)
            if d==0: continue
            ad=abs(d)
            if ad & (ad-1) or ad>256: continue
            cnt+=1
            mg=lattice_mg(G)
            key=canon(mg)
            if key in found: continue
            sig,_=signature(G)
            c=mg.gauss_c()[0]
            hits=[name for name,x in T.items() if mg.mods==x.mods and mg.value_dist()==x.value_dist()]
            found[key]=(G,sig,d,c,hits)
            print("n=%d det=%d sig=%d mods=%s c=%d hits=%s G=%s"%(n,d,sig,mg.mods,c,hits,G), flush=True)
    print("done n=",n,"passing",cnt, flush=True)
print("total distinct:",len(found))
