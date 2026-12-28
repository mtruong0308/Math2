from sage.all import *
from sage.modules.free_quadratic_module_integer_symmetric import IntegralLattice
exec(open('search_rank15_setup.sage').read().split('# test')[0])
G=gram_of(['A1','D6','D8']); R=IntegralLattice(G); D=R.discriminant_group()
B=D.V().basis_matrix()
print('B',B)
h=[x for x in D if x.q()==0 and x!=0][0]
print('h',tuple(h),'lift',h.lift())
hstd=h.lift()*B
print('hstd',hstd)
L1=R.overlattice([h.lift()])
print('wrong det',L1.determinant(), 'even?', L1.is_even())
L2=R.overlattice([hstd])
print('right det',L2.determinant(), 'even?', L2.is_even())
print('L2 gram', L2.gram_matrix())
print('disc', L2.discriminant_group().invariants(), qdist(L2.discriminant_group()))
# action test on D
def act_on_D(h, g):
    # g integer matrix in standard coords, isometry of R
    # action on V coords: A = B*g*B^{-1}
    A = B * g * B.inverse()
    assert all(x.denominator()==1 for x in A.list())
# let's just compute in V coords
def diag_inv_D(n):
    P = identity_matrix(ZZ,n); P[n-2,n-2]=0; P[n-1,n-1]=0; P[n-2,n-1]=1; P[n-1,n-2]=1; return P
def embed_block(ncols, r, P):
    M = identity_matrix(ZZ,ncols)
    for i in range(P.nrows()):
        for j in range(P.ncols()):
            M[r+i,r+j]=P[i,j]
    return M
tau6=embed_block(15,1,diag_inv_D(6))
A = B*tau6*B.inverse()
print('A integral?', all(x.denominator()==1 for x in A.list()))
print('A',A)
print('h lift times A', h.lift()*A)
print('D of it', D(h.lift()*A))
