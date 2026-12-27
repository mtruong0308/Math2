from sage.all import *
from sage.quadratic_forms.quadratic_form__neighbors import neighbor_iteration
import time
def cartan_D(n):
    M = matrix(ZZ, n, n, 0)
    for i in range(n): M[i,i] = 2
    for i in range(n-3): M[i,i+1] = M[i+1,i] = -1
    M[n-3,n-2] = M[n-2,n-3] = -1
    M[n-3,n-1] = M[n-1,n-3] = -1
    return M
def cartan_E8():
    return matrix(ZZ,[[2,-1,0,0,0,0,0,0],[-1,2,-1,0,0,0,0,0],[0,-1,2,-1,0,0,0,-1],[0,0,-1,2,-1,0,0,0],[0,0,0,-1,2,-1,0,0],[0,0,0,0,-1,2,-1,0],[0,0,0,0,0,-1,2,0],[0,0,-1,0,0,0,0,2]])
A1 = matrix(ZZ,[[2]])
G15 = block_diagonal_matrix([A1,cartan_D(6),cartan_E8()])
Q = QuadraticForm(ZZ,G15)
mass = Q.conway_mass()
print('mass', mass, flush=True)
for p in [3]:
    t=time.time()
    set_random_seed(1)
    try:
        res = neighbor_iteration([Q], p, mass=mass, algorithm='random', max_neighbors=200)
        print('p',p,'found',len(res),'time',time.time()-t)
        s=QQ(0)
        for R in res:
            aut=R.number_of_automorphisms(); s+=QQ(1)/aut
            roots=len(R.short_vector_list_up_to_length(2)[1])
            print('det',R.det(),'aut',aut,'roots',roots)
        print('sum',s,'eq',s==mass)
    except Exception as e:
        import traceback; traceback.print_exc()
