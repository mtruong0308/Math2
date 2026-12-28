# Exact Kneser p-neighbour enumeration in the rank-9 genus of Delta_3^1,
# starting from the seed A1^2 + E7, p = 3 and p = 5.
# Run: sage neighbor_rank9.sage
from sage.all import *
from sage.quadratic_forms.quadratic_form__neighbors import neighbor_iteration
exec(open('lib_lattice.sage').read())

G = block_diagonal_matrix([cartan_A(1), cartan_A(1), cartan_E7()])
Q = QuadraticForm(ZZ, G)
mass = Q.conway_mass()
print('Rank-9 seed A1^2+E7: det =', G.det(), ' signature =', Q.signature_vector())
print('Genus mass (exact) =', mass)
expected_orders = [20643840, 23224320]
expected_roots  = [114, 130]
for p in [3, 5]:
    print(f'\n--- Kneser {p}-neighbours ---')
    set_random_seed(20241216)
    res = neighbor_iteration([Q], p, mass=mass, algorithm='random', max_neighbors=500)
    orders = sorted([int(R.number_of_automorphisms()) for R in res])
    roots  = sorted([len(R.short_vector_list_up_to_length(2)[1]) for R in res])
    print('classes found:', len(res))
    print('|O(L)|:', orders)
    print('#roots:', roots)
    s = sum(QQ(1)/QQ(o) for o in orders)
    print('sum 1/|O(L)| =', s)
    assert len(res) == 2
    assert orders == expected_orders, orders
    assert roots == expected_roots, roots
    assert s == mass
    # identify Gram matrices of the two classes (up to the basis returned by Sage)
    for idx,R in enumerate(res):
        GM = R.matrix()
        print(f'  class {idx}: aut={R.number_of_automorphisms()}, roots={len(R.short_vector_list_up_to_length(2)[1])}')
        print('   Gram matrix:', [list(row) for row in GM.rows()])
print('\nNeighbour enumeration certificate complete: exactly 2 classes, mass = sum 1/|O(L)|.')
