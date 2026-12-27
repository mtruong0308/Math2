from sage.all import *
def cartan_D(n):
    M = matrix(ZZ, n, n, 0)
    for i in range(n): M[i,i] = 2
    for i in range(n-3): M[i,i+1] = M[i+1,i] = -1
    M[n-3,n-2] = M[n-2,n-3] = -1
    M[n-3,n-1] = M[n-1,n-3] = -1
    return M
C = [[2,-1,0,0,0,0,0,0],[-1,2,-1,0,0,0,0,0],[0,-1,2,-1,0,0,0,-1],[0,0,-1,2,-1,0,0,0],[0,0,0,-1,2,-1,0,0],[0,0,0,0,-1,2,-1,0],[0,0,0,0,0,-1,2,0],[0,0,-1,0,0,0,0,2]]
E8 = matrix(ZZ,C)
for name,G in [('E8',E8),('D8',cartan_D(8)),('A1',matrix(ZZ,[[2]])),('E6',None)]:
    if G is None: continue
    Q=QuadraticForm(ZZ,G)
    print(name,'det',G.det(),'mass',Q.conway_mass(),'aut',Q.number_of_automorphisms(),'1/aut',QQ(1)/Q.number_of_automorphisms(),'genus',Q.CS_genus_symbol_list())
