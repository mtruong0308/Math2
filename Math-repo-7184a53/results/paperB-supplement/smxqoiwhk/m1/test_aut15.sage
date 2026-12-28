from sage.all import *
import time
exec(open('lib_lattice.sage').read())
comps=['A1','D6','D8']; G=gram_of(comps); R=IntegralLattice(G)
h=tuple(QQ(x)/2 for x in [1,1,0,1,0,0,1,1,0,1,0,1,0,1,0])
L=R.overlattice([vector(QQ,h)]); GL=L.gram_matrix()
print('start',flush=True)
t=time.time()
try:
    A=L.orthogonal_group()
    print('orth group gens?',A,'order',A.order(),'time',time.time()-t,flush=True)
except Exception as e:
    print('err',type(e),e,flush=True)
