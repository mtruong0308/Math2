from sage.all import *
def bd(*Ms):
    n=sum(M.nrows() for M in Ms)
    B=matrix(ZZ,n,n,0)
    s=0
    for M in Ms:
        r=M.nrows(); B[s:s+r,s:s+r]=M; s+=r
    return B
C=RootSystem(['E',7]).cartan_matrix()
G=bd(matrix(ZZ,[[2]]),matrix(ZZ,[[2]]),C)
print('rank9 det',G.det(),'mass',QuadraticForm(ZZ,G).conway_mass())
G17=bd(G,RootSystem(['E',8]).cartan_matrix())
print('rank17 det',G17.det())
m=QuadraticForm(ZZ,G17).conway_mass()
print('rank17 mass',m, 'float',float(m))
print('reciprocal',1/m, float(1/m))
