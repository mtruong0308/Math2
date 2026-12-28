from sage.all import *
from sage.modules.free_quadratic_module_integer_symmetric import IntegralLattice
exec(open('search_rank15_setup.sage').read().split('# test')[0])
G=gram_of(['A1','D6','D8']); R=IntegralLattice(G); D=R.discriminant_group()
V=D.V(); B=V.basis_matrix()
h=[x for x in D if x.q()==0 and x!=0][0]
v=h.lift()
print('v',v, 'vGv', v*G*v)
print('v*B',v*B, 'sq', (v*B)*G*(v*B))
print('basis matrix rows')
for row in V.basis(): print(row)
print('V is Rdual?', V==R.dual_lattice())
# How are elements represented? try V(row)?
print('v equals linear comb?')
print('coeff to get v:', v*B.inverse())
print('B*v', (B*v.column()).transpose())
# action: maybe D element action x*g works with g coerced to V endomorphism?
try:
    print('x*id', h*identity_matrix(ZZ,15))
except Exception as e: print('id err',e)
