from sage.all import *
def cartan_E(n):
    if n == 6:
        G = [[2,0,-1,0,0,0],[0,2,0,-1,0,0],[-1,0,2,-1,0,0],[0,-1,-1,2,-1,0],[0,0,0,-1,2,-1],[0,0,0,0,-1,2]]
    if n == 7:
        G = [[2,0,-1,0,0,0,0],[0,2,0,-1,0,0,0],[-1,0,2,-1,0,0,0],[0,-1,-1,2,-1,0,0],[0,0,0,-1,2,-1,0],[0,0,0,0,-1,2,-1],[0,0,0,0,0,-1,2]]
    return matrix(ZZ,G)
for n in [6,7]:
    Q=QuadraticForm(ZZ,cartan_E(n)); G=Q.automorphism_group()
    print('E',n,'aut order',G.order(),'W order',WeylGroup(['E',n]).order())
    negI=-identity_matrix(ZZ,n)
    print(' -I in G?', G(negI) in G if False else (negI in G))
