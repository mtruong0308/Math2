from sage.all import *
from sage.modules.free_quadratic_module_integer_symmetric import IntegralLattice
exec(open('search_rank15_setup.sage').read().split('# test')[0])
G=gram_of(['A1','D6','D8']); R=IntegralLattice(G); D=R.discriminant_group()
print('D.V parent/basis', D.V(), D.V().basis_matrix())
x = D.gens()[1]
print('gens x',x,'lift',x.lift(),'parent',x.lift().parent())
y = [z for z in D if z.q()==0 and z!=0][0]
print('iter y',y,'lift',y.lift(),'parent',y.lift().parent())
print('same?', x.lift()==y.lift())
print('ambient', R.ambient_module())
print('V == ambient?', D.V()==R.ambient_module())
print('V basis matrix', D.V().basis_matrix())
print('V coordinate conversion?')
print('D.V().basis()', D.V().basis())
# Try lift for gens vs elements
for z in list(D)[:3]:
    print('z',z,'lift',z.lift(), 'parent', z.lift().parent())
