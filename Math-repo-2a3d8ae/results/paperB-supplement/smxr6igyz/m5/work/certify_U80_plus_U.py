from fractions import Fraction
p=5; d=16*p; c=49
# basis e1,f1,e2,f2,v for L = U^2 + <80>
G=[[0,1,0,0,0],[1,0,0,0,0],[0,0,0,1,0],[0,0,1,0,0],[0,0,0,0,d]]
def bilW(x,y): return x[0]*y[1]+x[1]*y[0]+x[2]*y[3]+x[3]*y[2]
y=(-15,1,0,0)
A=[[-19, 450, -15, 30],
   [2, -19, -1, 2],
   [2, 30, -5, 12],
   [-1, -15, 3, -5]]
# H columns action on (e1,f1,e2,f2,v)
H=[[0]*5 for _ in range(5)]
for i in range(4):
    for j in range(4):
        H[i][j]=A[i][j]
    H[i][4]=d*y[i]
Jy=[y[1],y[0],y[3],y[2]]
for j in range(4):
    H[4][j]=Jy[j]
H[4][4]=c
print('H=')
for row in H: print(row)
def matmul(A,B):
    n=len(A); m=len(B[0]); k=len(B)
    return [[sum(A[i][t]*B[t][j] for t in range(k)) for j in range(m)] for i in range(n)]
def transpose(A): return [list(x) for x in zip(*A)]
I=[[1 if i==j else 0 for j in range(5)] for i in range(5)]
Gm=G
H2=matmul(H,H)
assert H2==I, H2
# H^T G H = G
lhs=matmul(transpose(H),matmul(G,H))
assert lhs==G, lhs
# determinant ±1
# use fractions/sympy
import sympy as sp
print('det',sp.Matrix(H).det())
# action on discriminant generator x0=v/80: H(v) mod 80
col=[H[i][4] for i in range(5)]
print('H(v)=',col)
diff=[col[i]-(c if i==4 else 0)*(1 if i==4 else 0) for i in range(5)]
# compare c*v = (0,0,0,0,c)
cv=[0,0,0,0,c]
print('H(v)-c v=',[col[i]-cv[i] for i in range(5)])
assert all((col[i]-cv[i])%d==0 for i in range(4)) # for v component difference 0 actually
# in lattice d*L means coordinates multiples d
assert all(x%d==0 for x in [col[i]-cv[i] for i in range(4)])
# trace etc
print('trace',sum(H[i][i] for i in range(5)))
# explicit section: Q={1,31,49,79}; H acts 49. -I acts 79 (=-1 mod80). Product -H acts31.
# H and -I commute; section q->H^a (-I)^b. Check
for u in [1,31,49,79]:
    matches=[('I',1),('-I',79),('H',49),('-H',31)]
    pass
print('CERTIFIED: involution in O(L) with pi(H)=49, so L=U^2+<80> splits.')
