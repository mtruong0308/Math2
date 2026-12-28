from sage.all import *
E8=matrix(ZZ,[[2,-1,0,0,0,0,0,0],[-1,2,-1,0,0,0,0,0],[0,-1,2,-1,0,0,0,-1],[0,0,-1,2,-1,0,0,0],[0,0,0,-1,2,-1,0,0],[0,0,0,0,-1,2,-1,0],[0,0,0,0,0,-1,2,0],[0,0,-1,0,0,0,0,2]])
v=vector(ZZ,[1,0,0,0,0,0,0,0])
form=[sum(v[j]*E8[j,i] for j in range(8)) for i in range(8)]
M=matrix(ZZ,[form+[-3]])
print('M',M, M.dimensions())
K=M.right_kernel()
print('K',K, K.basis_matrix(), K.rank())
