from sage.all import *
import time
def cartan_D(n):
    M = matrix(ZZ, n, n, 0)
    for i in range(n): M[i,i] = 2
    for i in range(n-3): M[i,i+1] = M[i+1,i] = -1
    M[n-3,n-2] = M[n-2,n-3] = -1
    M[n-3,n-1] = M[n-1,n-3] = -1
    return M
def cartan_E7():
    return matrix(ZZ,[[2,-1,0,0,0,0,0],[-1,2,-1,0,0,0,0],[0,-1,2,-1,0,0,-1],[0,0,-1,2,-1,0,0],[0,0,0,-1,2,-1,0],[0,0,0,0,-1,2,0],[0,0,-1,0,0,0,2]])
def cartan_E8():
    return matrix(ZZ,[[2,-1,0,0,0,0,0,0],[-1,2,-1,0,0,0,0,0],[0,-1,2,-1,0,0,0,-1],[0,0,-1,2,-1,0,0,0],[0,0,0,-1,2,-1,0,0],[0,0,0,0,-1,2,-1,0],[0,0,0,0,0,-1,2,0],[0,0,-1,0,0,0,0,2]])
A1 = matrix(ZZ,[[2]])
for name,G in [('rank7', block_diagonal_matrix([A1, cartan_D(6)])),
               ('rank9', block_diagonal_matrix([A1,A1,cartan_E7()])),
               ('rank15', block_diagonal_matrix([A1,cartan_D(6),cartan_E8()]))]:
    Q = QuadraticForm(ZZ,G)
    t=time.time(); mass=Q.conway_mass(); print(name,'det',G.det(),'mass',mass,'time',time.time()-t)
    print('genus', Q.CS_genus_symbol_list())
    t=time.time(); aut=Q.number_of_automorphisms(); print('aut',aut,'time',time.time()-t)
    t=time.time(); sv=Q.short_vector_list_up_to_length(2); print('roots',len(sv[1]),'time',time.time()-t)
