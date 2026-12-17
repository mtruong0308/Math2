import sympy as sp
p=sp.symbols('p', positive=True)
# only p=5 mod8; r=(3p+1)/8 integer, m0=3r
r=(3*p+1)/8
y=(-3*r, 1, 0, 0)
v=(3*r, 1, 3, -(1+r))
c=6*p+1
d=16*p
def bil(x,y): return x[0]*y[1]+x[1]*y[0]+x[2]*y[3]+x[3]*y[2]
Jy=[y[1],y[0],y[3],y[2]]; Jv=[v[1],v[0],v[3],v[2]]
print('y^2=',sp.factor(bil(y,y)), 'v^2=',sp.factor(bil(v,v)), 'v.y=',sp.factor(bil(v,y)))
# A formula sign +1
A=sp.zeros(4,4)
n=bil(y,y); m=bil(v,v)
for i in range(4):
  for j in range(4):
    A[i,j]=sp.simplify((sp.Integer(1) if i==j else 0) - (1+c)/n*y[i]*Jy[j] - 2/m*v[i]*Jv[j])
# simplify as linear in p?
print('A=')
sp.pprint(sp.simplify(A))
# check A entries integer for p=8k+5 symbolic in k
k=sp.symbols('k', integer=True)
# substitute p=8k+5
Ak=sp.simplify(A.subs(p,8*k+5))
print('A(k) denoms?', [sp.factor(sp.denom(x)) for row in Ak.tolist() for x in row])
sp.pprint(Ak)
# H
H=sp.zeros(5,5)
for i in range(4):
  for j in range(4): H[i,j]=A[i,j]
  H[i,4]=d*y[i]
for j in range(4): H[4,j]=Jy[j]
H[4,4]=c
Hk=sp.simplify(H.subs(p,8*k+5))
print('Hk=')
sp.pprint(Hk)
G=sp.diag(sp.Matrix([[0,1],[1,0]]),sp.Matrix([[0,1],[1,0]]),d)
# check identities symbolic in p
print('H^2-I', sp.simplify((H*H-sp.eye(5))))
print('HTGH-G', sp.simplify(H.T*G*H-G))
# action
col=H[:,4]
cv=sp.Matrix([0,0,0,0,c])
print('H(v)-c v=', sp.simplify(col-cv))
for i in range(4):
    print(i, sp.simplify((col[i])/d))
# after substitution p=8k+5, H(v)-c v divisible d?
for i in range(4):
    print('div',i, sp.factor(sp.simplify((col[i]-cv[i])/(d))))
