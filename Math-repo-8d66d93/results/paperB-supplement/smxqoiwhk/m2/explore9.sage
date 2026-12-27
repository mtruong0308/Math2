from sage.all import *
from sage.quadratic_forms.quadratic_form__neighbors import neighbor_iteration
import time
def cartan_E7():
    return matrix(ZZ,[[2,-1,0,0,0,0,0],[-1,2,-1,0,0,0,0],[0,-1,2,-1,0,0,-1],[0,0,-1,2,-1,0,0],[0,0,0,-1,2,-1,0],[0,0,0,0,-1,2,0],[0,0,-1,0,0,0,2]])
A1=matrix(ZZ,[[2]])
G9=block_diagonal_matrix([A1,A1,cartan_E7()])
Q=QuadraticForm(ZZ,G9); mass=Q.conway_mass()
print('mass',mass,'autseed',Q.number_of_automorphisms(),'ratio',mass*Q.number_of_automorphisms())
for p in [3]:
    t=time.time(); set_random_seed(12345)
    try:
        res=neighbor_iteration([Q],p,mass=mass,algorithm='random',max_neighbors=500)
        print('p',p,'found',len(res),'time',time.time()-t)
        s=QQ(0)
        for R in res:
            aut=R.number_of_automorphisms(); roots=len(R.short_vector_list_up_to_length(2)[1]); s+=QQ(1)/aut
            print(' aut',aut,'roots',roots,'det',R.det())
        print('sum',s,'eq',s==mass)
    except Exception as e:
        import traceback; traceback.print_exc()
