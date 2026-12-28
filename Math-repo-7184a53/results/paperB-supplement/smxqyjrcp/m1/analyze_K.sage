from sage.all import *
import json
data=json.load(open('recon_struct_grams.json'))
def root_basis(G):
    Q=QuadraticForm(ZZ,G)
    vecs=Q.short_vector_list_up_to_length(2)[1]
    roots=[vector(ZZ,v) for v in set(tuple(v) for v in vecs)]
    M=matrix(ZZ, roots)
    H=M.hermite_form()
    nz=[row for row in H.rows() if any(row)]
    return matrix(ZZ,nz)
for idx,Glist in enumerate(data):
    G=matrix(ZZ,Glist)
    B=root_basis(G)
    r=B.nrows(); n=G.nrows()
    # kernel of B*G
    A=B*G
    K=A.right_kernel_matrix()  # rows basis of kernel over ZZ?
    # ensure integer
    K=matrix(ZZ, K)
    GK=K*G*K.transpose()
    print(idx, "r=",r, "k=",n-r, "rootdet=", B*G*B.transpose(), flush=True) if False else None
    detR=(B*G*B.transpose()).det()
    detK=GK.det()
    print(idx, "roots=",len(B.rows()) if False else "r",r,"detR",detR,"detK",detK,"Kdiag",[GK[i,i] for i in range(GK.nrows())], flush=True)
    # print Gram K for small k
    if n-r<=6:
        print("   Kgram", [[int(GK[i,j]) for j in range(GK.ncols())] for i in range(GK.nrows())], flush=True)
