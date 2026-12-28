from sage.all import *
def cartan_A(n):
    M = matrix(ZZ, n, n, 0)
    for i in range(n): M[i,i]=2
    for i in range(n-1): M[i,i+1]=M[i+1,i]=-1
    return M
def cartan_D(n):
    M = matrix(ZZ, n, n, 0)
    for i in range(n): M[i,i]=2
    for i in range(n-3): M[i,i+1]=M[i+1,i]=-1
    M[n-3,n-2]=M[n-2,n-3]=-1
    M[n-3,n-1]=M[n-1,n-3]=-1
    return M
def cartan_E8():
    return matrix(ZZ, [[2,-1,0,0,0,0,0,0],[-1,2,-1,0,0,0,0,0],[0,-1,2,-1,0,0,0,-1],
                       [0,0,-1,2,-1,0,0,0],[0,0,0,-1,2,-1,0,0],[0,0,0,0,-1,2,-1,0],
                       [0,0,0,0,0,-1,2,0],[0,0,-1,0,0,0,0,2]])
G = block_diagonal_matrix([matrix(ZZ,[[2]]), cartan_D(6), cartan_E8(), cartan_E8()])
print(G.det(), G.is_positive_definite())
Q = QuadraticForm(ZZ, G)
m = Q.conway_mass()
print("conway_mass:", m)
print("float:", float(m))
# rank 15 seed A1+D6+E8
G15 = block_diagonal_matrix([matrix(ZZ,[[2]]), cartan_D(6), cartan_E8()])
m15 = QuadraticForm(ZZ, G15).conway_mass()
print("rank15 mass:", m15, float(m15))
G7 = block_diagonal_matrix([matrix(ZZ,[[2]]), cartan_D(6)])
print("rank7 mass:", QuadraticForm(ZZ, G7).conway_mass(), float(QuadraticForm(ZZ,G7).conway_mass()))
