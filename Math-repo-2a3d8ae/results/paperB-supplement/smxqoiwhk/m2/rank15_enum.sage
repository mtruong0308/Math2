from sage.all import *
from sage.quadratic_forms.quadratic_form__neighbors import neighbor_iteration
import json, time
def cartan_D(n):
    M = matrix(ZZ, n, n, 0)
    for i in range(n): M[i,i] = 2
    for i in range(n-3): M[i,i+1] = M[i+1,i] = -1
    M[n-3,n-2] = M[n-2,n-3] = -1
    M[n-3,n-1] = M[n-1,n-3] = -1
    return M
def cartan_E8():
    return matrix(ZZ,[[2,-1,0,0,0,0,0,0],[-1,2,-1,0,0,0,0,0],[0,-1,2,-1,0,0,0,-1],[0,0,-1,2,-1,0,0,0],[0,0,0,-1,2,-1,0,0],[0,0,0,0,-1,2,-1,0],[0,0,0,0,0,-1,2,0],[0,0,-1,0,0,0,0,2]])
A1 = matrix(ZZ,[[2]])
G15 = block_diagonal_matrix([A1,cartan_D(6),cartan_E8()])
Q = QuadraticForm(ZZ,G15)
mass = Q.conway_mass()
set_random_seed(1)
res = neighbor_iteration([Q], 3, mass=mass, algorithm='random', max_neighbors=200)
print('num',len(res))
data=[]
for i,R in enumerate(res):
    G=R.matrix()
    aut=R.number_of_automorphisms()
    roots=R.short_vector_list_up_to_length(2)[1]
    # span of roots
    V = matrix(QQ, roots)
    rk = V.rank()
    print(i, 'aut', aut, 'nroots', len(roots), 'rankroots', rk)
    data.append({'idx':i,'aut':str(aut),'nroots':len(roots),'rankroots':int(rk),'G':[[int(x) for x in row] for row in G.rows()]})
print('sum eq', sum(QQ(1)/QQ(d['aut']) for d in data)==mass)
with open('rank15_classes.json','w') as f: json.dump(data,f)
