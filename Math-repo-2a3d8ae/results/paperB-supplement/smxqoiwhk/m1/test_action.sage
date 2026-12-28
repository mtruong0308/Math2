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
tau6=embed_block(15,1,diag_inv_D(6)); tau8=embed_block(15,7,diag_inv_D(8))
x=D.gens()[1]
print('x',x,'lift',x.lift())
print('lift*P', x.lift()*tau6)
try:
    print('D(lift*P)', D(x.lift()*tau6))
except Exception as e: print('err',e)
try:
    print('x action lift?', D(x.lift()*tau6).q())
except Exception as e: print('err2',e)
# maybe need matrix in hom space? print dir D action
print([m for m in dir(x) if 'act' in m or 'mul' in m or 'lift' in m])
