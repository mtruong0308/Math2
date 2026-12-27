import sympy as sp
s=sp.symbols('s', nonzero=True)
# p=(8s+1)/5, c=16s+1, n=-10s, v=(-5s,-1,-2s,s), y=(-5s,1,0,0)
def bil(x,y): return x[0]*y[1]+x[1]*y[0]+x[2]*y[3]+x[3]*y[2]
y=(-5*s,1,0,0); v=(-5*s,-1,-2*s,s)
n=bil(y,y); m=bil(v,v); c=16*s+1
print('n',sp.factor(n),'m',sp.factor(m))
Jy=[y[1],y[0],y[3],y[2]]; Jv=[v[1],v[0],v[3],v[2]]
A=sp.zeros(4,4)
for i in range(4):
  for j in range(4):
    val=sp.Integer(1) if i==j else sp.Integer(0)
    val -= (1+c)/n * y[i]*Jy[j]
    val -= 2/m * v[i]*Jv[j]
    A[i,j]=sp.factor(sp.simplify(val))
sp.pprint(A)
print('A y + c y=', [sp.simplify(sum(A[i,j]*y[j] for j in range(4))+c*y[i]) for i in range(4)])
# check A^2 + d y y^T J = I with d=16p? d=16(8s+1)/5
p=(8*s+1)/5; d=16*p
print('p',p)
M=sp.simplify(A*A + d*sp.Matrix(y)*sp.Matrix([Jy]))
print('A^2+d yyJ-I=',sp.simplify(M-sp.eye(4)))
# integrality denominators
print('denoms:', [sp.factor(sp.denom(x)) for row in A.tolist() for x in row])
