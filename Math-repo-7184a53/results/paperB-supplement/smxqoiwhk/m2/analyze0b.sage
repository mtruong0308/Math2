exec(open('structure_lib.sage').read())
import json, time
from collections import Counter
data=json.load(open('rank15_classes.json'))
G=matrix(ZZ,data[0]['G'])
L=IntegralLattice(G)
D=L.discriminant_group()
el=list(D)
lifts=[vector(QQ,list(x.lift())) for x in el]
def frac_key(v): return tuple((v[i]-v[i].floor()) for i in range(len(v)))
keys={frac_key(v):i for i,v in enumerate(lifts)}
A=L.orthogonal_group(); gens=[matrix(QQ,g.matrix()) for g in A.gens()]
for i,M in enumerate(gens):
    # order up to 20
    P=identity_matrix(QQ,15); ordv=None
    for k in range(1,50):
        P=P*M
        if P==identity_matrix(QQ,15): ordv=k; break
    print('gen',i,'order',ordv,'M^2=I?',M*M==identity_matrix(QQ,15))
# Find R and K
roots,simple,C,B=root_simple_data(G)
print('rankR',len(simple),'Cdet',C.det(),'Bdet',B.det())
# R basis rows B (13 x 15). K = orthogonal complement of R in L: x in L with x G B^T = 0
# Solve integer kernel: x (row, integer) such that x G B^T = 0.
Mmat=(G*B.transpose())  # 15x13
ker=Mmat.right_kernel_matrix()  # rows basis of rational kernel? integer?
print('ker shape',ker.nrows(),ker.ncols())
# integer kernel basis: use hermite/saturation
Kmat=ker.change_ring(ZZ) if all(x in ZZ for x in ker.list()) else None
print('ker entries integer?', all(x in ZZ for x in ker.list()))
# Better: K = L ∩ W: integer solutions x in Z^15 with x G B^T=0.
# Use Sage integer kernel via smith form or `Mmat.left_kernel_matrix()`? 
# Solve using block matrix: [Mmat^T | I]? Use `ker = Mmat.right_kernel_matrix()` over Q then saturate.
from sage.matrix.matrix_integer_dense import Matrix_integer_dense
Ksat = Matrix(ZZ, ker).saturation() if False else None
# get lattice saturation of rows of ker
Krows=Matrix(ZZ, [[int(x) for x in row] for row in ker.rows()]).saturation()
print('Krows',Krows)
GK=Krows*G*Krows.transpose()
print('GK',GK,'det',GK.det())
# Check K rows in L and orthogonal to B
print('orth',Krows*G*B.transpose())
