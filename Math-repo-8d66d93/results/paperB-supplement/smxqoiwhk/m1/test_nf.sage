from sage.all import *
from collections import Counter
exec(open('lib_lattice.sage').read())
# target normal forms
G7=gram_of(['A1','D6']); D7=IntegralLattice(G7).discriminant_group()
G9a=gram_of(['A1','A1','E7']); D9a=IntegralLattice(G9a).discriminant_group()
G9b=gram_of(['A1','D8']); D9b=IntegralLattice(G9b).discriminant_group()
print('D7 nf',D7.normal_form())
print('D9a nf',D9a.normal_form())
print('D9b nf',D9b.normal_form())
print('eq nf 9a9b?', D9a.normal_form()==D9b.normal_form())
print('grams equal?', D9a.normal_form().gram_matrix_quadratic()==D9b.normal_form().gram_matrix_quadratic(), D9a.normal_form().invariants(), D9b.normal_form().invariants())
# negative forms
G9an=-G9a
D9an=IntegralLattice(G9an).discriminant_group()
print('neg nf eq D7?',D9an.normal_form()==D7.normal_form(), D9an.normal_form().gram_matrix_quadratic()==D7.normal_form().gram_matrix_quadratic())
# check qdist from keys for negative
D,keys=disc_keys(IntegralLattice(-G7))
print('neg G7 qdist',dict(Counter(qval_key(k,-G7) for k in keys)))
