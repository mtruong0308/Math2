from sage.all import *
def cartan_D(n):
    M = matrix(ZZ, n, n, 0)
    for i in range(n): M[i,i] = 2
    for i in range(n-3): M[i,i+1] = M[i+1,i] = -1
    M[n-3,n-2] = M[n-2,n-3] = -1
    M[n-3,n-1] = M[n-1,n-3] = -1
    return M
A1=matrix(ZZ,[[2]]); GD=cartan_D(12); GR=block_diagonal_matrix([GD,A1,A1])
Ginv=GR.inverse()
for which,label in [(0,'v'),(11,'s')]:
    w=vector(QQ,Ginv.column(which)); w[12]+=QQ(1)/2; w[13]+=QQ(1)/2
    print(label, 'norm', w*GR*w)
    B=matrix(QQ,14,14,0)
    for i in range(12): B[i,i]=1
    B[12,12]=1; B[13,:]=w
    GL=(B*GR*B.transpose()).change_ring(ZZ)
    Q=QuadraticForm(ZZ,GL)
    roots=Q.short_vector_list_up_to_length(2)[1]
    print(label,'det',GL.det(),'roots',len(roots),'aut',Q.number_of_automorphisms())
