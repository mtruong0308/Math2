from sage.all import *
from sage.modules.free_quadratic_module_integer_symmetric import IntegralLattice
G=block_diagonal_matrix([matrix(ZZ,[[2]]), matrix(ZZ,[[2,-1],[-1,2]])])
R=IntegralLattice(G); D=R.discriminant_group()
P=identity_matrix(ZZ,3); P[1,1]=0;P[2,2]=0;P[1,2]=1;P[2,1]=1
x=list(D)[1]
v=x.lift(); print('v',v,'parent',v.parent())
print('v*P',v*P)
print('G*v?', G*v.column())
print('v as row times G', v*G)
# maybe v*P multiplies by matrix in basis of V? Let's inspect result parent
w=v*P; print('w parent',w.parent(), w)
# Try convert w to ambient standard: w * B?
B=D.V().basis_matrix(); print('B',B)
print('w*B', w*B)
print('v*B', v*B)
# What is ambient coords of x? maybe lift() already standard; check inner product v G v^T vs v.parent inner product?
print('v G v', v*G*v)
try: print('inner product?', v.parent().inner_product_matrix())
except Exception as e: print('no ip',e)
