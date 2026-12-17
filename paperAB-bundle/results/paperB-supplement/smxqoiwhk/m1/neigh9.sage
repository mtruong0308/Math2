from sage.all import *
from sage.quadratic_forms.quadratic_form__neighbors import neighbor_iteration
def cartan_E7():
    return matrix(ZZ,[[2,-1,0,0,0,0,0],[-1,2,-1,0,0,0,0],[0,-1,2,-1,0,0,-1],[0,0,-1,2,-1,0,0],[0,0,0,-1,2,-1,0],[0,0,0,0,-1,2,0],[0,0,-1,0,0,0,2]])
A1 = matrix(ZZ,[[2]])
G9 = block_diagonal_matrix([A1,A1,cartan_E7()])
Q = QuadraticForm(ZZ,G9)
mass = Q.conway_mass()
for p in [3,5,7]:
    print('=== p =',p)
    set_random_seed(12345)
    try:
        res = neighbor_iteration([Q], p, mass=mass, algorithm='random', max_neighbors=500)
        print('found',len(res))
        for R in res:
            print('det',R.det(),'aut',R.number_of_automorphisms(),'roots',len(R.short_vector_list_up_to_length(2)[1]))
        s = sum(QQ(1)/QQ(R.number_of_automorphisms()) for R in res)
        print('sum',s,'mass',mass,'eq',s==mass)
    except Exception as e:
        print('ERR',type(e),e)
