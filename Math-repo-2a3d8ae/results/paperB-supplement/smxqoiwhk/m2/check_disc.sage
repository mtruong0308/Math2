from sage.all import *
from collections import Counter
def cartan_D(n):
    M = matrix(ZZ, n, n, 0)
    for i in range(n): M[i,i] = 2
    for i in range(n-3): M[i,i+1] = M[i+1,i] = -1
    M[n-3,n-2] = M[n-2,n-3] = -1
    M[n-3,n-1] = M[n-1,n-3] = -1
    return M
def cartan_E8():
    return matrix(ZZ,[[2,-1,0,0,0,0,0,0],[-1,2,-1,0,0,0,0,0],[0,-1,2,-1,0,0,0,-1],[0,0,-1,2,-1,0,0,0],[0,0,0,-1,2,-1,0,0],[0,0,0,0,-1,2,-1,0],[0,0,0,0,0,-1,2,0],[0,0,-1,0,0,0,0,2]])
A1=matrix(ZZ,[[2]])
tests=[('D6',cartan_D(6)),('A1+D6',block_diagonal_matrix([A1,cartan_D(6)])),('A1+D6+E8',block_diagonal_matrix([A1,cartan_D(6),cartan_E8()]))]
for name,G in tests:
    L=IntegralLattice(G)
    D=L.discriminant_group()
    print(name,'order',D.cardinality(),'inv',D.invariants())
    qs=[]
    for x in D:
        qs.append(x.q())
    print(Counter([QQ(q) for q in qs]))
    print('bilin gram',D.gram_matrix_bilinear())
