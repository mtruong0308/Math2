from sage.all import *
import time, json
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
G_D14 = cartan_D(14)
G_E8D6 = block_diagonal_matrix([E8,cartan_D(6)])
Q_D14 = QuadraticForm(ZZ, G_D14)
Q_E8D6 = QuadraticForm(ZZ, G_E8D6)
mass = Q_D14.conway_mass()
print('mass', mass)
set_random_seed(20240101)
t=time.time()
res = neighbor_iteration([Q_D14, Q_E8D6], 3, mass=mass, algorithm='random', max_neighbors=200, verbose=False)
print('found', len(res), 'time', time.time()-t)
# ensure distinct and mass sum
data = []
for Q in res:
    aut = Q.number_of_automorphisms()
    G = Q.Hessian_matrix().change_ring(ZZ)
    data.append({'G': G, 'aut': int(aut)})
    print('aut', aut)
print('sum', sum(QQ(1)/QQ(d['aut']) for d in data), 'mass', mass)
# deduplicate by G? just print det and G
import pickle
with open('rank14_classes.pkl','wb') as f:
    pickle.dump([(matrix(ZZ,d['G']), int(d['aut'])) for d in data], f)
print('saved')
