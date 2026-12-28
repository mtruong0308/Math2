exec(open('structure_lib.sage').read())
import json, time
from collections import Counter
data=json.load(open('rank15_classes.json'))
G=matrix(ZZ,data[0]['G'])
roots,simple,C,B=root_simple_data(G)
print('rankR',len(simple),'Cdet',C.det())
print('B shape',B.nrows(),B.ncols())
# K = integer kernel of x G B^T = 0
Mmat=G*B.transpose()  # 15 x 13
ker=Mmat.left_kernel_matrix()  # rows
print('ker',ker)
# saturate integer rows
K=matrix(ZZ, [[ZZ(x) for x in row] for row in ker.rows()]).saturation()
print('K rows',K,'det', (K*G*K.transpose()).det())
GK=K*G*K.transpose()
print('GK',GK)
# Check K primitive in L? and R \cap K etc.
# R basis B; L/(R+K) index? Compute Smith normal form of stacked matrix [B;K] (15+2 rows? rank 15)
# K rows are 2 independent; B rows 13; stacked 15x15 rows
BK=matrix(ZZ, list(B.rows())+list(K.rows()))
print('BK shape',BK.nrows(),BK.ncols(),'det',BK.det())
# L contains R+K; index |det BK|? Since rows are coords in L basis, [L : R+K] = |det BK|? yes if full rank.
print('index L/(R+K)',abs(BK.det()))
# Express K basis vectors in R basis? Gram of K ok.
# Analyze O(K)
LK=IntegralLattice(GK)
AK=LK.discriminant_group()
print('A_K card',AK.cardinality(),'inv',AK.invariants(),'q',Counter(x.q() for x in AK))
AKL=LK.orthogonal_group()
print('O(K) gens',len(AKL.gens()),'autK',GK.automorphism_group if False else LK.number_of_automorphisms())
for g in AKL.gens(): print(matrix(g.matrix()))
# Compare |O(L)| / (|W(A13)|*|O(R)/W|)
print('W(A13)',factorial(14),'|O(L)|/(14!)',QQ(data[0]['aut'])/factorial(14))
