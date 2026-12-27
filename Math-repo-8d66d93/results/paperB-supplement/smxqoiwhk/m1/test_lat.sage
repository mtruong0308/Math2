from sage.all import *
from sage.modules.free_quadratic_module_integer_symmetric import IntegralLattice, FreeQuadraticModule_integer_symmetric
G = matrix(ZZ,[[2,0],[0,2]])
L = IntegralLattice(G)
print(type(L), L)
D = L.discriminant_group()
print(type(D), D, D.order() if hasattr(D,'order') else '?')
print([x for x in dir(D) if not x.startswith('_')])
print('gens', D.gens(), 'invariants', D.invariants())
print('q', [D.quadratic_form()(x) if hasattr(D,'quadratic_form') else None])
