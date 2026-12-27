from sage.all import *
from sage.quadratic_forms.quadratic_form__neighbors import neighbor_iteration
def cartan_D(n):
    M = matrix(ZZ, n, n, 0)
    for i in range(n): M[i,i] = 2
    for i in range(n-3): M[i,i+1] = M[i+1,i] = -1
    M[n-3,n-2] = M[n-2,n-3] = -1
    M[n-3,n-1] = M[n-1,n-3] = -1
    return M
for name,G,p in [('D6',cartan_D(6),3), ('D8',cartan_D(8),3)]:
    Q=QuadraticForm(ZZ,G)
    mass=Q.conway_mass()
    print('===',name,'mass',mass,'aut',Q.number_of_automorphisms())
    set_random_seed(123)
    res=neighbor_iteration([Q],p,mass=mass,algorithm='random',max_neighbors=200)
    print('found',len(res), 'sum', sum(QQ(1)/R.number_of_automorphisms() for R in res), 'mass',mass)
    for R in res: print(' aut', R.number_of_automorphisms(), 'roots', len(R.short_vector_list_up_to_length(2)[1]))
