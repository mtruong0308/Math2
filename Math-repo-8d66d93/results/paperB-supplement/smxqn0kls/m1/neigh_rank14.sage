from sage.all import *
import time
from sage.quadratic_forms.quadratic_form__neighbors import neighbor_iteration

def cartan_D(n):
    M = matrix(ZZ, n, n, 0)
    for i in range(n): M[i,i] = 2
    for i in range(n-3): M[i,i+1] = M[i+1,i] = -1
    M[n-3,n-2] = M[n-2,n-3] = -1
    M[n-3,n-1] = M[n-1,n-3] = -1
    return M
C = [[2,-1,0,0,0,0,0,0],[-1,2,-1,0,0,0,0,0],[0,-1,2,-1,0,0,0,-1],[0,0,-1,2,-1,0,0,0],[0,0,0,-1,2,-1,0,0],[0,0,0,0,-1,2,-1,0],[0,0,0,0,0,-1,2,0],[0,0,-1,0,0,0,0,2]]
E8 = matrix(ZZ,C); A1 = matrix(ZZ,[[2]])
G1 = cartan_D(14)
G2 = block_diagonal_matrix([E8,cartan_D(6)])
Q1 = QuadraticForm(ZZ, G1); Q2 = QuadraticForm(ZZ, G2)
for nm,Q in [('D14',Q1),('E8+D6',Q2)]:
    t=time.time(); a=Q.number_of_automorphisms(); print(nm,'aut',a,'time',time.time()-t)
print('mass', Q1.conway_mass())
print('genus1', Q1.global_genus_symbol())
print('genus2', Q2.global_genus_symbol())
t=time.time()
res = neighbor_iteration([Q1,Q2], 3, mass=Q1.conway_mass(), algorithm='random', max_neighbors=50, verbose=True)
print('neighbor iteration done', len(res), 'time', time.time()-t)
for i,Q in enumerate(res):
    print(i, 'det', Q.det(), 'aut', Q.number_of_automorphisms())
