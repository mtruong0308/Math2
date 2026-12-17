from sage.all import *
def cartan_D(n):
    M = matrix(ZZ, n, n, 0)
    for i in range(n): M[i,i] = 2
    for i in range(n-3): M[i,i+1] = M[i+1,i] = -1
    M[n-3,n-2] = M[n-2,n-3] = -1
    M[n-3,n-1] = M[n-1,n-3] = -1
    return M
C = [[2,-1,0,0,0,0,0,0],[-1,2,-1,0,0,0,0,0],[0,-1,2,-1,0,0,0,-1],[0,0,-1,2,-1,0,0,0],[0,0,0,-1,2,-1,0,0],[0,0,0,0,-1,2,-1,0],[0,0,0,0,0,-1,2,0],[0,0,-1,0,0,0,0,2]]
E8 = matrix(ZZ,C); A1 = matrix(ZZ,[[2]])
for name, G in [('A1^2', block_diagonal_matrix([A1,A1])),
                ('D6', cartan_D(6)),
                ('D10', cartan_D(10)),
                ('D14', cartan_D(14)),
                ('E8+A1^2', block_diagonal_matrix([E8,A1,A1])),
                ('E8+D6', block_diagonal_matrix([E8,cartan_D(6)]))]:
    Q = QuadraticForm(ZZ, 2*G)
    print('===',name, 'rank', G.nrows(), 'detG', G.det(), 'Q.det', Q.det())
    print('  mass =', Q.conway_mass())
    print('  aut =', Q.number_of_automorphisms())
    print('  genus =', Q.CS_genus_symbol_list())
