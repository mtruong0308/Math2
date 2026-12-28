from sage.all import *
C = [[2,-1,0,0,0,0,0,0],[-1,2,-1,0,0,0,0,0],[0,-1,2,-1,0,0,0,-1],[0,0,-1,2,-1,0,0,0],[0,0,0,-1,2,-1,0,0],[0,0,0,0,-1,2,-1,0],[0,0,0,0,0,-1,2,0],[0,0,-1,0,0,0,0,2]]
E8=matrix(ZZ,C)
Q=QuadraticForm(ZZ, block_diagonal_matrix([E8,E8]))
print('mass E8^2', Q.conway_mass())
a=Q.number_of_automorphisms()
print('aut E8^2', a, '1/aut', QQ(1)/a, 'ratio', Q.conway_mass()*a)
