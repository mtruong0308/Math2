from sage.all import *
from sage.modules.free_quadratic_module_integer_symmetric import IntegralLattice
G=block_diagonal_matrix([matrix(ZZ,[[2]]), matrix(ZZ,[[2,-1],[-1,2]])])
R=IntegralLattice(G); D=R.discriminant_group()
print('D',D,'gens',D.gens(),'invs',D.invariants())
for x in D:
    print('x',tuple(x),'lift',x.lift(),'parent',x.lift().parent())
P=identity_matrix(ZZ,3); P[1,1]=0;P[2,2]=0;P[1,2]=1;P[2,1]=1
print('P',P)
x=D.gens()[1]
v=x.lift(); print('v',v); print('v*P',v*P)
print('v*P*G',v*P*G)
# what if use matrix action on D directly
print('x*P?')
try: print(x*P)
except Exception as e: print('err',e)
# try lift parenth
print('x.lift()*P parent', (x.lift()*P).parent())
# check whether v*P lies in V: convert to V?
V=D.V()
print('V basis', V.basis_matrix())
print('V contains v*P?', V.is_submodule((x.lift()*P).parent().span([x.lift()*P])))
