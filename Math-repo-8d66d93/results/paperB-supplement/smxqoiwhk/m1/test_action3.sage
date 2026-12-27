from sage.all import *
from sage.modules.free_quadratic_module_integer_symmetric import IntegralLattice
exec(open('search_rank15_setup.sage').read().split('# test')[0])
G=gram_of(['A1','D6','D8']); R=IntegralLattice(G); D=R.discriminant_group()
print('D.V', D.V(), D.V().basis_matrix())
print('D.W', D.W(), D.W().basis_matrix())
x=D.gens()[1]
v=x.lift(); print('v',v,'parent',v.parent(), 'parent is V?', v.parent()==D.V())
# standard ambient coordinates: multiply by basis matrix of V? V basis matrix rows?
print('V basis matrix', D.V().basis_matrix())
# if v is line vector in basis of V, ambient coord = v * V.basis_matrix()
print('v*basismat', v*D.V().basis_matrix())
# maybe V basis matrix maps standard -> V or V -> standard? check R basis matrix
print('R basis matrix', R.basis_matrix())
print('R dual basis', R.dual_lattice().basis_matrix())
