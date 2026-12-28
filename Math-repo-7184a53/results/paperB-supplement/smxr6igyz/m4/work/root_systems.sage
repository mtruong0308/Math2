from sage.all import *
import json

def root_count_and_type(G):
    Q=QuadraticForm(ZZ,G)
    vecs=Q.short_vector_list_up_to_length(2)[1]  # list of vectors? check
    # short_vector_list_up_to_length returns list of lists? inspect
    roots=[vector(ZZ,list(v)) for v in vecs]
    # ensure roots are exactly norm 2
    roots=[r for r in roots if r*G*r==2]
    if not roots: return 0,None
    # generic rho in rationals
    import random
    random.seed(int(12345))
    while True:
        rho=vector(QQ,[random.randint(-100,100) for _ in range(G.nrows())])
        ips=[r*G*rho for r in roots]
        if all(x!=0 for x in ips): break
    pos=[r for r,x in zip(roots,ips) if x>0]
    posset={tuple(r) for r in pos}
    simple=[]
    # a positive root is simple iff not sum of two positive roots
    for r in pos:
        decomposable=False
        for s in pos:
            d=tuple(r-s)
            if d in posset:
                decomposable=True; break
        if not decomposable: simple.append(r)
    # Gram matrix of simple roots
    C=matrix(ZZ,[[simple[i]*G*simple[j] for j in range(len(simple))] for i in range(len(simple))])
    # classify connected components
    r=len(simple)
    adj=[[j for j in range(r) if j!=i and C[i,j]!=0] for i in range(r)]
    seen=set(); comps=[]
    for i in range(r):
        if i in seen: continue
        stack=[i]; seen.add(i); comp=[]
        while stack:
            u=stack.pop(); comp.append(u)
            for v in adj[u]:
                if v not in seen: seen.add(v); stack.append(v)
        comps.append(comp)
    types=[]
    for comp in comps:
        k=len(comp)
        Cc=C[comp][:,comp] if False else matrix(ZZ,[[C[comp[i],comp[j]] for j in range(k)] for i in range(k)])
        # degree pattern classify ADE: A_k path (2 endpoints deg1); D_k one deg3 endpoint...; E6,E7,E8
        degs=sorted([sum(1 for j in range(k) if j!=i and Cc[i,j]!=0) for i in range(k)])
        if k==1: typ='A1'
        elif degs.count(1)==2 and max(degs)<=2: typ=f'A{k}'
        elif degs.count(1)==3 and degs.count(3)==1:
            # D_k or E; distinguish by k and shape
            dd=int(Cc.det())
            if k==6 and dd==3: typ='E6'
            elif k==7 and dd==2: typ='E7'
            elif k==8 and dd==1: typ='E8'
            elif dd==4: typ=f'D{k}'
            else: typ=f'?det{dd}'
        else: typ=f'?{degs}'
        types.append(typ)
    return len(roots), '+'.join(sorted(types))

def cartan_A(n):
    M=matrix(ZZ,n,n,0)
    for i in range(n): M[i,i]=2
    for i in range(n-1): M[i,i+1]=M[i+1,i]=-1
    return M
def cartan_E(n):
    if n==6:
        G=[[2,0,-1,0,0,0],[0,2,0,-1,0,0],[-1,0,2,-1,0,0],[0,-1,-1,2,-1,0],[0,0,0,-1,2,-1],[0,0,0,0,-1,2]]
    if n==7:
        G=[[2,0,-1,0,0,0,0],[0,2,0,-1,0,0,0],[-1,0,2,-1,0,0,0],[0,-1,-1,2,-1,0,0],[0,0,0,-1,2,-1,0],[0,0,0,0,-1,2,-1],[0,0,0,0,0,-1,2]]
    return matrix(ZZ,G)
A8=cartan_A(8); E6A2=block_diagonal_matrix([cartan_E(6),cartan_A(2)])
E7=cartan_E(7); gvec=vector(QQ,[0,-1/2,0,0,-1/2,0,1/2]); ip=E7*gvec
Gc1=matrix(QQ,8,8,0); Gc1[:7,:7]=E7
for i in range(7): Gc1[i,7]=ip[i]; Gc1[7,i]=ip[i]
Gc1[7,7]=6; Gc1=matrix(ZZ,Gc1)
E8=matrix(ZZ,[[2,-1,0,0,0,0,0,0],[-1,2,-1,0,0,0,0,0],[0,-1,2,-1,0,0,0,-1],[0,0,-1,2,-1,0,0,0],[0,0,0,-1,2,-1,0,0],[0,0,0,0,-1,2,-1,0],[0,0,0,0,0,-1,2,0],[0,0,-1,0,0,0,0,2]])
v=vector(ZZ,[1,0,1,0,0,0,0,0]); form=[sum(v[j]*E8[j,i] for j in range(8)) for i in range(8)]
M=matrix(ZZ,[form+[-3]]); K=M.right_kernel().basis_matrix(); B=matrix(ZZ,8,8,[list(K.row(i)[:8]) for i in range(8)])
G84=B*E8*B.transpose()
for name,G in [('A8',A8),('E7glue',Gc1),('G84',G84),('E6+A2',E6A2)]:
    print(name, root_count_and_type(G))
