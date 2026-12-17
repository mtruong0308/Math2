from sage.all import *
from collections import Counter
import time
exec(open('lib_lattice.sage').read())
comps=['A1','D6','D8']; G=gram_of(comps); R=IntegralLattice(G); n=15
h=tuple(QQ(x)/2 for x in [1,1,0,1,0,0,1,1,0,1,0,1,0,1,0])
print('h',h,flush=True)
L=R.overlattice([vector(QQ,h)])
GL=L.gram_matrix()
print('det',GL.det(),'even',L.is_even(),'posdef',GL.is_positive_definite(),flush=True)
Q=QuadraticForm(ZZ,GL)
t=time.time(); sv=Q.short_vector_list_up_to_length(2); print('sv time',time.time()-t,flush=True)
print('len sv',[len(x) for x in sv],flush=True)
cand=[v for lst in sv for v in lst if vector(ZZ,v)*GL*vector(ZZ,v)==2]
print('norm2',len(cand),flush=True)
D=L.discriminant_group(); print('DL',D.invariants(),dict(Counter(x.q() for x in D)),flush=True)
W=2*(2**5*720)*(2**7*40320); print('W',W,flush=True)
# try sage aut with alarm? skip for now
