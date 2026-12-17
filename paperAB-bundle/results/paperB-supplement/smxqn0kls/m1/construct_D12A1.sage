from sage.all import *
def cartan_D(n):
    M = matrix(ZZ, n, n, 0)
    for i in range(n): M[i,i] = 2
    for i in range(n-3): M[i,i+1] = M[i+1,i] = -1
    M[n-3,n-2] = M[n-2,n-3] = -1
    M[n-3,n-1] = M[n-1,n-3] = -1
    return M
n=12
GD = cartan_D(n)
GR = block_diagonal_matrix([GD, matrix(ZZ,[[2]]), matrix(ZZ,[[2]])])
print('det GR', GR.det())
# w coords: G_R^{-1} e_12? indices 0..13; D part 0..11, A1s 12,13
Ginv = GR.inverse()
# fundamental weight lambda corresponding to alpha_12 (index 11)
w = vector(QQ, Ginv.column(11))
w[12] += QQ(1)/2
w[13] += QQ(1)/2
print('w', w)
print('w norm', (w*GR*w))
print('2w in R?', [2*x for x in w])
# basis: alpha_0..alpha_11, e (index12), w (drop f index13)
B = matrix(QQ, 14, 14, 0)
for i in range(12): B[i,i]=1
B[12,12]=1
B[13,:] = w
# Actually rows of B are basis vectors in R coords; want rows: e_1..e_12, e_13, w
B = matrix(QQ, 14, 14, 0)
for i in range(12):
    B[i,i]=1
B[12,12]=1
B[13,13]=0
B[13,:]=w
GL = (B*GR*B.transpose()).change_ring(ZZ)
print('GL det', GL.det())
print('GL even diag', all(GL[i,i]%2==0 for i in range(14)))
print('GL posdef', GL.is_positive_definite())
print(GL)
Q = QuadraticForm(ZZ, GL)
print('aut', Q.number_of_automorphisms())
print('mass', Q.conway_mass())
# roots Q=1
sv=Q.short_vector_list_up_to_length(2)
print('roots', len(sv[1]) if len(sv)>1 else 0)
