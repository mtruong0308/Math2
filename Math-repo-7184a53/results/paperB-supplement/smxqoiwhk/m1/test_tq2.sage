from sage.all import *
from sage.modules.free_quadratic_module_integer_symmetric import IntegralLattice
G = matrix(ZZ,[[2,0],[0,2]])
D = IntegralLattice(G).discriminant_group()
print('value_module_qf', D.value_module_qf(), D.value_module_qf().n)
for g in D.gens():
    print('gen',g,'q',g.q(), 'lift', g.lift(), 'inner', g.lift().inner_product(g.lift()))
print('all elements')
for x in D:
    print(x, x.q())
print('submodule example')
g0 = D.gens()[0]
S = D.submodule([g0])
print('S', S, S.invariants())
print('orth', D.orthogonal_submodule_to(S))
print([x for x in dir(D) if 'quo' in x or 'sub' in x or 'orth' in x])
