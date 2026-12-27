from sage.all import *
from collections import Counter
import time
exec(open('lib_lattice.sage').read())
comps=['A1','D6','D8']; G=gram_of(comps); R=IntegralLattice(G); n=15
h=tuple(QQ(x)/2 for x in [1,1,0,1,0,0,1,1,0,1,0,1,0,1,0])
print('h',h)
L=R.overlattice([vector(QQ,h)])
GL=L.gram_matrix()
print('det',GL.det(),'even',L.is_even(),'posdef',GL.is_positive_definite())
Q=QuadraticForm(ZZ,GL)
sv=Q.short_vector_list_up_to_length(2)
roots=[vector(ZZ,v) for v in sv[1]]
print('num roots',len(roots))  # careful index: list index 2? check
# prior script used sv[1]?? Let's inspect lengths
print('len sv',[len(x) for x in sv])
roots=[vector(ZZ,v) for v in Q.short_vector_list_up_to_length(2)[2]] if len(sv)>2 else []
print('roots index2',len(roots))
# Actually short_vector_list_up_to_length(2) gives lists by length 0,1,2? prior used [1] for norm2? let's test len each
for i,lst in enumerate(sv): print('idx',i,'len',len(lst))
# choose the list with 174
cand=[lst for lst in sv if len(lst)>0]
roots=[vector(ZZ,v) for lst in sv for v in lst if vector(ZZ,v)*GL*vector(ZZ,v)==2]
print('norm2 roots',len(roots))
# components
Rmat=matrix(ZZ,roots); Inn=Rmat*GL*Rmat.transpose(); N=len(roots)
parent=list(range(N))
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
print('components',sorted([(len(v),Rmat[v,:].rank()) for v in compsd.values()]))
D=L.discriminant_group()
print('DL',D.invariants(),dict(Counter(x.q() for x in D)))
t=time.time()
aut=QuadraticForm(ZZ,GL).number_of_automorphisms()
print('sage aut',aut,'time',time.time()-t)
2*(2**5*720)*(2**7*40320)
print('W',W,'eq',aut==W)
