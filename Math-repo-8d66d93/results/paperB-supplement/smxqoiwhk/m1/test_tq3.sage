from sage.all import *
from sage.modules.free_quadratic_module_integer_symmetric import IntegralLattice
# D8 + A1
def cartan_D(n):
    M = matrix(ZZ, n, n, 0)
    for i in range(n): M[i,i] = 2
    for i in range(n-3): M[i,i+1] = M[i+1,i] = -1
    M[n-3,n-2] = M[n-2,n-3] = -1
    M[n-3,n-1] = M[n-1,n-3] = -1
    return M
G = block_diagonal_matrix([cartan_D(8), matrix(ZZ,[[2]])])
D = IntegralLattice(G).discriminant_group()
print('D', D)
print('normal', D.normal_form())
# list all submodules
subs = D.all_submodules()
print('num submodules', len(subs))
for S in subs:
    print(S.invariants(), S.order() if hasattr(S,'order') else S.cardinality())
# orthogonal complement and quotient
S = subs[1]
print('S',S)
O = D.orthogonal_submodule_to(S)
print('O', O)
try:
    Q = O.quotient(S)
    print('quot', Q, Q.quadratic_product() if hasattr(Q,'quadratic_product') else '')
except Exception as e:
    print('quot err', type(e), e)
