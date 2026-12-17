from sage.all import *
from sage.modules.free_quadratic_module_integer_symmetric import IntegralLattice
from collections import Counter
exec(open('search_rank15_setup.sage').read().split('# test')[0])

comps=['A1','D6','D8']
G=gram_of(comps)
R=IntegralLattice(G)
D=R.discriminant_group()
print('D',D,'order',D.cardinality(),'gens',D.gens(),'invs',D.invariants())
subs=D.all_submodules()
print('num subs',len(subs))
for S in subs:
    if S.cardinality()==2:
        # isotropic?
        gens=S.gens()
        iso=all(h.q()==0 for h in gens)
        print('order2 sub', [tuple(h) for h in gens], 'iso',iso)
# also elements isotropic
print('isotropic elements:')
for x in D:
    if x.q()==0:
        print(tuple(x), x.lift())
