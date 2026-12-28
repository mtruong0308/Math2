from sage.all import *
from sage.modules.free_quadratic_module_integer_symmetric import IntegralLattice
exec(open('search_rank15_setup.sage').read().split('# test')[0])
G=gram_of(['A1','D6','D8']); R=IntegralLattice(G); D=R.discriminant_group()
def diag_inv_D(n):
    P = identity_matrix(ZZ,n); P[n-2,n-2]=0; P[n-1,n-1]=0; P[n-2,n-1]=1; P[n-1,n-2]=1; return P
def embed_block(ncols, r, P):
    M = identity_matrix(ZZ,ncols)
    for i in range(P.nrows()):
        for j in range(P.ncols()):
            M[r+i,r+j]=P[i,j]
    return M
tau6=embed_block(15,1,diag_inv_D(6))
print('tau6'); print(tau6)
x=D.gens()[1]
v=x.lift(); print('v parent',v.parent(), 'v',v)
print('v*tau6', v*tau6)
print('tau6*v?', (tau6*v.column()).transpose())
print('basis of ambient', R.ambient_module().basis())
print('R basis', R.basis_matrix())
print('R dual basis', R.dual_lattice().basis_matrix())
# how to act: maybe x*P works if P coerced to endomorphism of ambient? Try coercing P to ambient module endomorphism
try:
    print(x*tau6)
except Exception as e: print('x*P err',e)
# Try action via D(...) lifting: D(v*tau6) gave 0 earlier; check with correct P^T?
print('v*tau6^T', v*tau6.transpose())
print('D(v*tau6)', D(v*tau6))
print('D(v*tau6^T)', D(v*tau6.transpose()))
