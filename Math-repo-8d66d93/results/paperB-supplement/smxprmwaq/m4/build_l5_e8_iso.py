import sympy as sp
from sympy.matrices.normalforms import smith_normal_decomp
C=sp.Matrix([[2,0,-1,0,0,0,0,0],[0,2,0,-1,0,0,0,0],[-1,0,2,-1,0,0,0,0],[0,-1,-1,2,-1,0,0,0],[0,0,0,-1,2,-1,0,0],[0,0,0,0,-1,2,-1,0],[0,0,0,0,0,-1,2,-1],[0,0,0,0,0,0,-1,2]])
G=sp.zeros(10)
G[0,1]=G[1,0]=5
for i in range(8):
 for j in range(8): G[2+i,2+j]=C[i,j]
print('G=',G.tolist())
z=sp.Matrix([-2,-1,0,0,0,0,0,0])
v=sp.Matrix([1,-1]+list(z))
print('v=',list(v))
print('v norm', (v.T*G*v)[0])
print('Gv=',list(G*v))
print('gcd entries Gv',sp.gcd(list(G*v)))
# w = basis index3? Cz[3]=1 -> coordinate index 2+3=5 (0-based)
w=sp.zeros(10,1); w[5]=1
print('<v,w>=',(v.T*G*w)[0],'w2=',(w.T*G*w)[0])
wp=w - sp.Rational(int((w.T*G*w)[0]),2)*v
print('wp=',list(wp),'norm',(wp.T*G*wp)[0],'<v,wp>',(v.T*G*wp)[0])
# orthogonal complement of v,wp: equations rows (Gv)^T x=0, (Gwp)^T x=0
M=sp.Matrix.vstack((G*v).T,(G*wp).T)
bs=M.nullspace()
V=sp.Matrix.hstack(*bs)
den=sp.ilcm(*[sp.denom(x) for x in V]); V=V*den
S,U,Vr=smith_normal_decomp(sp.Matrix(V))
r=V.rank(); B=sp.Matrix(U.inv()[:,:r])
print('rank complement',r)
K=B.T*G*B
print('K Gram=',K.tolist(),'det',K.det())
print('K positive definite? eigenvals approx',[complex(x) for x in K.eigenvals().keys()])
# Assemble T columns: v,wp,B. T^T G T should diag(U,K)
T=sp.Matrix.hstack(v,wp,B)
print('det T',T.det())
GT=T.T*G*T
print('GT top-left2x2', [list(GT[i,:2]) for i in range(2)])
print('GT block check', GT==sp.diag(sp.Matrix([[0,1],[1,0]]),K))
# now compare K to A4+A4
A4=sp.Matrix([[2,-1,0,0],[-1,2,-1,0],[0,-1,2,-1],[0,0,-1,2]])
KA=sp.diag(A4,A4)
print('K==KA?',K==KA)
