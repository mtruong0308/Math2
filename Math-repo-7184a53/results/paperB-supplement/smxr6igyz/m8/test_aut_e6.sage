from sage.all import *
def cartan_E6():
    return matrix(ZZ, [[2,-1,0,0,0,0],[-1,2,-1,0,0,0],[0,-1,2,-1,0,-1],[0,0,-1,2,-1,0],[0,0,0,-1,2,0],[0,0,-1,0,0,2]])
C=cartan_E6()
L=IntegralLattice(C)
print([m for m in dir(L) if 'auto' in m or 'iso' in m or 'group' in m])
try:
    G=L.automorphisms()
    print('aut order', G.order(), type(G))
except Exception as e:
    print('err', type(e), e)
