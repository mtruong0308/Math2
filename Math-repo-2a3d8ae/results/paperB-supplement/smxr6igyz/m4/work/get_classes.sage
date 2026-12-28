from sage.all import *
from sage.quadratic_forms.quadratic_form__neighbors import neighbor_iteration
import json

def cartan_A(n):
    M = matrix(ZZ, n, n, 0)
    for i in range(n): M[i,i] = 2
    for i in range(n-1): M[i,i+1] = M[i+1,i] = -1
    return M
def cartan_E(n):
    if n == 6:
        G = [[2,0,-1,0,0,0],[0,2,0,-1,0,0],[-1,0,2,-1,0,0],[0,-1,-1,2,-1,0],[0,0,0,-1,2,-1],[0,0,0,0,-1,2]]
    return matrix(ZZ, G)

A8 = cartan_A(8)
E6A2 = block_diagonal_matrix([cartan_E(6), cartan_A(2)])
set_random_seed(20261217)
allclasses = []
for name, G in [('cyc', A8), ('hyp', E6A2)]:
    Q = QuadraticForm(ZZ, G)
    mass = Q.conway_mass()
    res = neighbor_iteration([Q], 2, mass=mass, algorithm='random', max_neighbors=500)
    # sort by automorphism order
    res = sorted(res, key=lambda R: R.automorphism_group().order())
    for i,R in enumerate(res):
        M = matrix(ZZ, R.matrix())
        allclasses.append({'genus': name, 'idx': i, 'G': [[int(x) for x in row] for row in M.rows()],
                           'aut': int(R.automorphism_group().order()),
                           'roots': int(len(R.short_vector_list_up_to_length(2)[1]))})
with open('work/classes.json','w') as f: json.dump(allclasses, f, indent=2)
print(json.dumps(allclasses, indent=2)[:2000])
print('saved', len(allclasses))
