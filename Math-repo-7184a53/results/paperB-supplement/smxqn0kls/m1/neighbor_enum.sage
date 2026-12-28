# Kneser p-neighbor enumeration (reproducible with fixed seed).
# Run: sage neighbor_enum.sage
from sage.all import *
from sage.quadratic_forms.quadratic_form__neighbors import neighbor_iteration

def cartan_D(n):
    M = matrix(ZZ, n, n, 0)
    for i in range(n): M[i,i] = 2
    for i in range(n-3): M[i,i+1] = M[i+1,i] = -1
    M[n-3,n-2] = M[n-2,n-3] = -1
    M[n-3,n-1] = M[n-1,n-3] = -1
    return M
E8 = matrix(ZZ,[[2,-1,0,0,0,0,0,0],[-1,2,-1,0,0,0,0,0],[0,-1,2,-1,0,0,0,-1],[0,0,-1,2,-1,0,0,0],[0,0,0,-1,2,-1,0,0],[0,0,0,0,-1,2,-1,0],[0,0,0,0,0,-1,2,0],[0,0,-1,0,0,0,0,2]])
A1 = matrix(ZZ,[[2]])

def report(label, seeds, p, max_neighbors=200):
    Qs = [QuadraticForm(ZZ,G) for G in seeds]
    mass = Qs[0].conway_mass()
    for Q in Qs[1:]:
        assert Q.conway_mass() == mass, 'seeds in different genera'
    set_random_seed(20240101)
    res = neighbor_iteration(Qs, p, mass=mass, algorithm='random', max_neighbors=max_neighbors)
    orders = [R.number_of_automorphisms() for R in res]
    roots = [len(R.short_vector_list_up_to_length(2)[1]) for R in res]
    s = sum(QQ(1)/QQ(o) for o in orders)
    print(f'{label}: p={p}, classes found={len(res)}')
    print('  |O(L)|:', sorted(orders, reverse=True))
    print('  #roots:', sorted(roots, reverse=True))
    print('  mass   :', mass)
    print('  sum 1/|O|:', s, ' equality:', s==mass)
    assert s == mass
    return res

report('rank 6 D6 genus (A_1^2-)', [cartan_D(6)], 3)
report('rank 10 A_1^2+ genus', [cartan_D(10), block_diagonal_matrix([E8,A1,A1])], 3)
report('rank 14 A_1^2- genus', [cartan_D(14), block_diagonal_matrix([E8,cartan_D(6)])], 3)
# rank 2: p=5 (x^2+y^2 anisotropic mod 3)
report('rank 2 A_1^2+ genus', [block_diagonal_matrix([A1,A1])], 5, max_neighbors=200)
print('Neighbor enumeration certificate complete.')
