exec(open('structure_lib.sage').read())
import json
from collections import Counter
data=json.load(open('rank15_classes.json'))
G=matrix(ZZ,data[0]['G'])
roots,simple,C,B=root_simple_data(G)
Mmat=G*B.transpose(); ker=Mmat.left_kernel_matrix()
K=matrix(ZZ, [[ZZ(x) for x in row] for row in ker.rows()]).saturation()
GK=K*G*K.transpose()
# Sage O(L) gens
L=IntegralLattice(G)
A=L.orthogonal_group()
gens=[matrix(QQ,g.matrix()) for g in A.gens()]
# express action on R basis: B (13x15), B M should be C_R * B
for idx,M in enumerate(gens):
    # solve X*B = B*M for X (13x13)
    BM=B*M
    X=BM * B.transpose() * (B*B.transpose()).inverse()  # works if B full row rank
    print('gen',idx,'X_R integral?',all(x in ZZ for x in X.list()),'X_R=')
    print(X)
    # check X B = B M
    print(' check',X*B==BM)
    # action on K: K M = Y K
    KM=K*M
    Y=KM*K.transpose()*(K*K.transpose()).inverse()
    print(' Y_K integral?',all(x in ZZ for x in Y.list()),'Y=',Y)
    # action on A_R: is X in W or outer? compute action on A_R
    # For x in R^*, X acts; compute on discr elements of C: row x -> x * X? Wait X acts on simple-root coeffs: phi(alpha_i)=sum_j X[i,j] alpha_j? Here X*B = B*M means row i of X gives coefficients of B_i M = phi(alpha_i) in B basis. So phi maps basis row i to row i of X; on row coords c, phi(c B)= sum c_i row_i(X) B? Actually c' = c X. 
    # compute action on AR
    AR=discr_elements(C)
    def mod1(t): return tuple(x-x.floor() for x in t)
    def actA(x,X): return mod1(vector(QQ,list(x))*X)
    perm=[]; ok=True
    for x in AR:
        y=actA(x,X)
        if y not in AR: ok=False; break
        perm.append(AR.index(y))
    print(' AR action ok',ok,'perm',perm[:20] if ok else None)
