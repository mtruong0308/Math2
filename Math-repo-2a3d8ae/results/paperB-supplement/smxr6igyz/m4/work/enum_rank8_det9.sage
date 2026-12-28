from sage.all import *
from sage.quadratic_forms.quadratic_form__neighbors import neighbor_iteration

def cartan_A(n):
    M = matrix(ZZ, n, n, 0)
    for i in range(n): M[i,i] = 2
    for i in range(n-1): M[i,i+1] = M[i+1,i] = -1
    return M
def cartan_E(n):
    # E6, E7, E8 Cartan via simple roots
    if n == 6:
        G = [[2,0,-1,0,0,0],[0,2,0,-1,0,0],[-1,0,2,-1,0,0],[0,-1,-1,2,-1,0],[0,0,0,-1,2,-1],[0,0,0,0,-1,2]]
    elif n == 7:
        G = [[2,0,-1,0,0,0,0],[0,2,0,-1,0,0,0],[-1,0,2,-1,0,0,0],[0,-1,-1,2,-1,0,0],[0,0,0,-1,2,-1,0],[0,0,0,0,-1,2,-1],[0,0,0,0,0,-1,2]]
    elif n == 8:
        G = [[2,-1,0,0,0,0,0,0],[-1,2,-1,0,0,0,0,0],[0,-1,2,-1,0,0,0,-1],[0,0,-1,2,-1,0,0,0],[0,0,0,-1,2,-1,0,0],[0,0,0,0,-1,2,-1,0],[0,0,0,0,0,-1,2,0],[0,0,-1,0,0,0,0,2]]
    return matrix(ZZ, G)

A8 = cartan_A(8)
E6A2 = block_diagonal_matrix([cartan_E(6), cartan_A(2)])
for name, G in [('A8',A8), ('E6+A2',E6A2)]:
    Q = QuadraticForm(ZZ, G)
    print(name, 'det', Q.det(), 'even', Q.is_even(), 'mass', Q.conway_mass(), 'aut', Q.automorphism_group().order(), 'roots', len(Q.short_vector_list_up_to_length(2)[1]))

set_random_seed(20261217)
for name, G in [('A8',A8), ('E6+A2',E6A2)]:
    Q = QuadraticForm(ZZ, G)
    mass = Q.conway_mass()
    res = neighbor_iteration([Q], 2, mass=mass, algorithm='random', max_neighbors=500)
    print('=== genus seed', name, 'classes', len(res), 'mass', mass)
    for i,R in enumerate(res):
        print(i, 'det', R.det(), 'aut', R.automorphism_group().order(), 'roots', len(R.short_vector_list_up_to_length(2)[1]), 'mass_recip', QQ(1)/R.automorphism_group().order())
    s = sum(QQ(1)/R.automorphism_group().order() for R in res)
    print('sum 1/aut', s, 'eq mass', s==mass)
