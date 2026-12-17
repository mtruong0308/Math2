from sage.all import *
import time
t=time.time()
W = WeylGroup(['E',6], prefix='s')
L = list(W)
print('len', len(L), 'time', time.time()-t)
# get explicit 6x6 matrices on simple root basis
C = CartanMatrix(['E',6])
A = matrix(ZZ, C)
print('Cartan', A)
# action on simple root coords: s_i(e_j) = e_j - A[j,i] e_i
gens=[]
for i in range(6):
    M = identity_matrix(ZZ,6)
    for j in range(6):
        M[j,i] = -A[j,i] if j!=i else 1
    gens.append(M)
print('gens', gens)
# check orders / group
G = MatrixGroup(gens)
print('group order', G.order())
