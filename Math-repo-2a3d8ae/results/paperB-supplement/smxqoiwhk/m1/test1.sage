from sage.all import *
def cartan_D(n):
    M = matrix(ZZ, n, n, 0)
    for i in range(n): M[i,i] = 2
    for i in range(n-3): M[i,i+1] = M[i+1,i] = -1
    M[n-3,n-2] = M[n-2,n-3] = -1
    M[n-3,n-1] = M[n-1,n-3] = -1
    return M
def cartan_E7():
    return matrix(ZZ,[[2,-1,0,0,0,0,0],[-1,2,-1,0,0,0,0],[0,-1,2,-1,0,0,-1],[0,0,-1,2,-1,0,0],[0,0,0,-1,2,-1,0],[0,0,0,0,-1,2,0],[0,0,-1,0,0,0,2]])
A1 = matrix(ZZ,[[2]])
G7 = block_diagonal_matrix([A1, cartan_D(6)])
G9 = block_diagonal_matrix([A1,A1,cartan_E7()])
for name,G in [('rank7',G7),('rank9',G9)]:
    Q = QuadraticForm(ZZ,G)
    print(name,'det',G.det(),'mass',Q.conway_mass(),'aut',Q.number_of_automorphisms())
    print('genus', Q.CS_genus_symbol_list())
