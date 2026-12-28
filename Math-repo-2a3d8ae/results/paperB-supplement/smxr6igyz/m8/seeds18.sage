from sage.all import *
import time
def cartan_D(n):
    M = matrix(ZZ, n, n, 0)
    for i in range(n): M[i,i] = 2
    for i in range(n-3): M[i,i+1] = M[i+1,i] = -1
    M[n-3,n-2] = M[n-2,n-3] = -1
    M[n-3,n-1] = M[n-1,n-3] = -1
    return M
C = [[2,-1,0,0,0,0,0,0],[-1,2,-1,0,0,0,0,0],[0,-1,2,-1,0,0,0,-1],[0,0,-1,2,-1,0,0,0],[0,0,0,-1,2,-1,0,0],[0,0,0,0,-1,2,-1,0],[0,0,0,0,0,-1,2,0],[0,0,-1,0,0,0,0,2]]
E8 = matrix(ZZ,C); A1 = matrix(ZZ,[[2]])
Gs = {'D18': cartan_D(18), 'E8+D10': block_diagonal_matrix([E8,cartan_D(10)]), 'E8^2+A1^2': block_diagonal_matrix([E8,E8,A1,A1])}
mass = None
for name,G in Gs.items():
    t=time.time(); Q=QuadraticForm(ZZ,G)
    m=Q.conway_mass(); mass=m
    a=Q.number_of_automorphisms()
    print(name, 'aut', a, 'mass', m, 'ratio mass*aut', float(m*a), 'time', time.time()-t, flush=True)
    roots = len(Q.short_vector_list_up_to_length(2)[1])
    print('  roots', roots, flush=True)
