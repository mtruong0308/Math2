from sage.all import *
from sage.modules.free_quadratic_module_integer_symmetric import IntegralLattice
G = matrix(ZZ,[[2,0],[0,2]])
L = IntegralLattice(G)
D = L.discriminant_group()
print('gram bilinear', D.gram_matrix_bilinear(), 'quad', D.gram_matrix_quadratic())
print('elements')
for x in D:
    print(x, D.quadratic_form()(x) if hasattr(D,'quadratic_form') else x.quadratic())
print(dir(D))
