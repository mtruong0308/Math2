from sage.all import *
C=matrix(ZZ,[[2,-1,0,0],[-1,2,-1,-1],[0,-1,2,0],[0,-1,0,2]])
P=matrix(ZZ,[[-1,0,0,0],[0,-1,-1,-1],[0,0,1,0],[0,0,0,1]])
print('P^T C P==C',P.transpose()*C*P==C)
print('P C P^T==C',P*C*P.transpose()==C)
print('P*C == C*P?', P*C==C*P)
Cinv=C.inverse()
# maybe basis matrix changes? L basis?
L=IntegralLattice(C)
print('L basis', L.basis_matrix())
print('gram', L.gram_matrix())
