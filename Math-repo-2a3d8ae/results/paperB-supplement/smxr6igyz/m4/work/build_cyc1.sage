from sage.all import *
import json
# E7 Cartan
def cartan_E(n):
    if n == 7:
        G=[[2,0,-1,0,0,0,0],[0,2,0,-1,0,0,0],[-1,0,2,-1,0,0,0],[0,-1,-1,2,-1,0,0],[0,0,0,-1,2,-1,0],[0,0,0,0,-1,2,-1],[0,0,0,0,0,-1,2]]
    if n == 6:
        G=[[2,0,-1,0,0,0],[0,2,0,-1,0,0],[-1,0,2,-1,0,0],[0,-1,-1,2,-1,0],[0,0,0,-1,2,-1],[0,0,0,0,-1,2]]
    return matrix(ZZ,G)
E7=cartan_E(7)
L7=IntegralLattice(E7); D7=L7.discriminant_group()
print('E7 discr', D7.invariants(), [x.q() for x in D7])
# dual basis of E7
Bd=L7.dual_lattice().basis_matrix()
print('Bd', Bd)
# find element g in E7^vee/E7 with q=3/4
for x in D7:
    print(tuple(x), x.q(), x.lift())
