from common import *
import time
classes14=load_grams('classes14.txt')
lattices = {
 'R10_D10': D(10),
 'R10_E8+A1^2': block_diagonal_matrix(E8(), matrix(ZZ,[[2,0],[0,2]])),
 'R14_D14': D(14),
 'R14_E8+D6': block_diagonal_matrix(E8(), D(6)),
 'R14_L4': classes14[2],
 'R14_L5': classes14[3],
}
# root count table
def root_type(nroots,nrank):
    # identify irreducible simply-laced by (nroots,rank)
    for n in range(1,30):
        if n*(n+1)==nroots and n==nrank: return f"A{n}"
    for n in range(4,30):
        if 2*n*(n-1)==nroots and n==nrank: return f"D{n}"
    if nrank==6 and nroots==72: return "E6"
    if nrank==7 and nroots==126: return "E7"
    if nrank==8 and nroots==240: return "E8"
    return f"?({nroots},{nrank})"

for name,G in lattices.items():
    n=G.nrows()
    Q=QuadraticForm(ZZ,G)
    roots=Q.short_vector_list_up_to_length(2)[1]  # Q=1 vectors (norm 2)
    roots=[vector(ZZ,r) for r in roots]
    print("="*50)
    print(name,"num roots",len(roots))
    # inner product via Gram
    R=len(roots)
    # build graph edges where |<a,b>|=1 (between distinct roots); cluster
    parent=list(range(R))
    def find(a):
        while parent[a]!=a:
            parent[a]=parent[parent[a]]; a=parent[a]
        return a
    def union(a,b):
        ra,rb=find(a),find(b)
        if ra!=rb: parent[ra]=rb
    # compute Gram of roots
    ip=[[ZZ(roots[i]*G*roots[j]) for j in range(R)] for i in range(R)]
    for i in range(R):
        for j in range(i+1,R):
            if ip[i][j]!=0:
                union(i,j)
    from collections import defaultdict
    comps=defaultdict(list)
    for i in range(R): comps[find(i)].append(i)
    types=[]
    for c in comps.values():
        # rank of span
        M=matrix(QQ,[roots[i] for i in c])
        rk=M.rank()
        # check irreducible simply-laced: connected by |ip|=1; count
        types.append((len(c),rk,root_type(len(c),rk)))
    types.sort(key=lambda x:(-x[1],-x[0]))
    print("  components (nroots,rank,type):",types)
    # verify all inner products are 0,±1 between distinct roots, ±2 for same/opposite
    bad=set()
    for i in range(R):
        for j in range(R):
            v=ip[i][j]
            if i==j:
                if v!=2: bad.add(('diag',v))
            elif v not in (-2,-1,0,1):
                bad.add(('off',v))
    print("  bad inner products:",bad)
    # check no opposite pair in same? roots alpha and -alpha have ip=-2; count
    opp=sum(1 for i in range(R) for j in range(i+1,R) if ip[i][j]==-2)
    print("  opposite pairs:",opp)
