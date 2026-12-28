from sage.all import *
from itertools import product
# quick structure check from certify output values via rebuilding D and Qauts as permutations
import json
classes=json.load(open('work/classes.json'))
def cartan_A(n):
    M=matrix(ZZ,n,n,0)
    for i in range(n): M[i,i]=2
    for i in range(n-1): M[i,i+1]=M[i+1,i]=-1
    return M
def cartan_E(n):
    if n==6:
        G=[[2,0,-1,0,0,0],[0,2,0,-1,0,0],[-1,0,2,-1,0,0],[0,-1,-1,2,-1,0],[0,0,0,-1,2,-1],[0,0,0,0,-1,2]]
    return matrix(ZZ,G)
# We'll just compute Q for E6+A2 and cyclic standard reps quickly by brute force using D.q lifts
E6=cartan_E(6); E6A2=block_diagonal_matrix([E6,cartan_A(2)])
def qlift(x): return QQ(x.q().lift())
def qeq(a,b): return ((a-b)/2).denominator()==1
def autq(G):
    L=IntegralLattice(G); D=L.discriminant_group(); els=list(D); n=len(els); idx={tuple(x):i for i,x in enumerate(els)}
    gens=list(D.gens()); orders=[int(g.additive_order()) for g in gens]
    coord={}
    for coeffs in product(*[range(o) for o in orders]):
        x=sum((coeffs[i]*gens[i] for i in range(len(gens))),D(0)); coord[tuple(x)]=coeffs
    res=[]
    for imgs in product(els,repeat=len(gens)):
        if any(orders[i]%int(imgs[i].additive_order())!=0 for i in range(len(gens))): continue
        perm=[]
        for x in els:
            c=coord[tuple(x)]; y=sum((c[i]*imgs[i] for i in range(len(gens))),D(0)); perm.append(idx[tuple(y)])
        if len(set(perm))!=n: continue
        if all(qeq(qlift(els[perm[i]]),qlift(els[i])) for i in range(n)): res.append(tuple(perm))
    res=sorted(set(res)); ident=tuple(range(n))
    def comp(p,q): return tuple(p[q[i]] for i in range(n))
    orders_q=[]
    for p in res:
        cur=p; k=1
        while cur!=ident: cur=comp(cur,p); k+=1
        orders_q.append(k)
    return len(res), sorted(orders_q)
for name,G in [('A8',cartan_A(8)),('E6+A2',E6A2)]:
    print(name, autq(G))
