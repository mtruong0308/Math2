from sage.all import *
from sage.quadratic_forms.quadratic_form__neighbors import neighbor_iteration
import time
def cartan_A(n):
    M = matrix(ZZ, n, n, 0)
    for i in range(n): M[i,i]=2
    for i in range(n-1): M[i,i+1]=M[i+1,i]=-1
    return M
def cartan_D(n):
    M = matrix(ZZ, n, n, 0)
    for i in range(n): M[i,i]=2
    for i in range(n-3): M[i,i+1]=M[i+1,i]=-1
    M[n-3,n-2]=M[n-2,n-3]=-1
    M[n-3,n-1]=M[n-1,n-3]=-1
    return M
def cartan_E8():
    return matrix(ZZ, [[2,-1,0,0,0,0,0,0],[-1,2,-1,0,0,0,0,0],[0,-1,2,-1,0,0,0,-1],
                       [0,0,-1,2,-1,0,0,0],[0,0,0,-1,2,-1,0,0],[0,0,0,0,-1,2,-1,0],
                       [0,0,0,0,0,-1,2,0],[0,0,-1,0,0,0,0,2]])
G = block_diagonal_matrix([matrix(ZZ,[[2]]), cartan_D(6), cartan_E8(), cartan_E8()])
Q = QuadraticForm(ZZ, G)
mass = Q.conway_mass()
print("mass", mass, float(mass))
set_random_seed(1)
t=time.time()
res = neighbor_iteration([Q], 3, mass=mass, algorithm='random', max_neighbors=100)
print('found', len(res), 'in', time.time()-t)
s=QQ(0)
for i,R in enumerate(res):
    aut=R.number_of_automorphisms()
    roots=len(R.short_vector_list_up_to_length(2)[1])
    s+=QQ(1)/QQ(aut)
    print(i, 'roots', roots, 'aut', aut, 'frac', float(QQ(1)/QQ(aut)))
print('sum', float(s), 'mass', float(mass), 'equal', s==mass)
