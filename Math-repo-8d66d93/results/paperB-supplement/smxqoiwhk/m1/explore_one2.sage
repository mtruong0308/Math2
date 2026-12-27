from sage.all import *
from sage.modules.free_quadratic_module_integer_symmetric import IntegralLattice
from collections import Counter
exec(open('search_rank15_setup.sage').read().split('# test')[0])

def diag_inv_D(n):
    P = identity_matrix(ZZ,n)
    P[n-2,n-2]=0; P[n-1,n-1]=0; P[n-2,n-1]=1; P[n-1,n-2]=1
    return P

comps=['A1','D6','D8']
G=gram_of(comps)
R=IntegralLattice(G)
D=R.discriminant_group()
# build out generators in ambient 15
def embed_block(ncols, r, P):
    # block r starting at offset
    M = identity_matrix(ZZ,ncols)
    for i in range(P.nrows()):
        for j in range(P.ncols()):
            M[r+i,r+j]=P[i,j]
    return M
# blocks offsets: A1 0 (rank1), D6 1..6, D8 7..14
tau6 = embed_block(15,1,diag_inv_D(6))
tau8 = embed_block(15,7,diag_inv_D(8))
for name,P in [('tau6',tau6),('tau8',tau8)]:
    print(name, P*G*P.transpose()==G)
    print('acts on D gens:', [tuple(x*P) for x in D.gens()])
# isotropic nonzero elements
iso=[x for x in D if x.q()==0 and x!=0]
print('number nonzero iso',len(iso))
seen=set()
k=0
for h in iso:
    L=R.overlattice([h.lift()])
    DL=L.discriminant_group()
    inv=tuple(DL.invariants())
    qd=qdist(DL)
    key=(inv, tuple(sorted(qd.items())))
    print('h',tuple(h),'det',L.determinant(),'inv',inv,'qdist',dict(qd),'delta32',is_delta3_2(DL),'delta31',is_delta3_1(DL))
    if is_delta3_2(DL):
        k+=1
        # root count
        sv=L.short_vectors(2)  # maybe?
        print('  root vectors type',type(sv))
        # stabilizer check on h: h*tau == h in D?
        stab=[]
        for nm,P in [('tau6',tau6),('tau8',tau8)]:
            hh=tuple(h*P)
            # find if hh==h
            if hh==tuple(h): stab.append(nm)
        print('  stab gens fixing h:',stab)
print('delta count',k)
