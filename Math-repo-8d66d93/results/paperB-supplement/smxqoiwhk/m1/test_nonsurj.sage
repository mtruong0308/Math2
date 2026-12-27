from sage.all import *
from collections import Counter
import time
exec(open('lib_lattice.sage').read())
comps=['A1','D6','D8']; G=gram_of(comps); R=IntegralLattice(G); n=15
h=tuple(QQ(x) for x in [1,1,0,1,0,0,1,0,0,0,0,0,0,0,0])
h=tuple(QQ(x)/2 for x in h)
print('h',h)
L=R.overlattice([vector(QQ,h)])
GL=L.gram_matrix()
print('GL determinant',GL.det())
print('GL',GL)
print('is_even',L.is_even(),'is_posdef',GL.is_positive_definite())
t=time.time(); sv=L.short_vectors(3); print('roots',len(sv[2]),'time',time.time()-t)
# root components
roots=sv[2]; Rmat=matrix(ZZ,roots); Inn=Rmat*GL*Rmat.transpose()
N=len(roots); parent=list(range(N))
def find(x):
    while parent[x]!=x: parent[x]=parent[parent[x]]; x=parent[x]
    return x
def union(a,b):
    ra,rb=find(a),find(b)
    if ra!=rb: parent[rb]=ra
for i in range(N):
    for j in range(i+1,N):
        if Inn[i,j]!=0: union(i,j)
compsd={}
for i in range(N): compsd.setdefault(find(i),[]).append(i)
for inds in compsd.values():
    print('component size',len(inds),'rank',Rmat[inds,:].rank())
# discriminant group
D=L.discriminant_group()
print('DL inv',D.invariants(),'qdist',dict(Counter(x.q() for x in D)))
# aut via sage
t=time.time()
try:
    aut=QuadraticForm(ZZ,GL).number_of_automorphisms()
    print('sage aut',aut,'time',time.time()-t)
except Exception as e:
    print('aut err',type(e),e)
# W(R) order
W=2*(2**5*720)*(2**7*40320)
print('W(R)',W)
print('equal?',aut==W if 'aut' in dir() else None)
