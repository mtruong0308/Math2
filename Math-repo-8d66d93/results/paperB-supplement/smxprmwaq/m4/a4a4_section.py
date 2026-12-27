#!/usr/bin/env python3
import sympy as sp
C4=sp.Matrix([[2,-1,0,0],[-1,2,-1,0],[0,-1,2,-1],[0,0,-1,2]])
G=sp.diag(C4,C4)
I4=sp.eye(4)
# lifts on A4^2
n1=sp.diag(-I4,I4); n2=sp.diag(I4,-I4)
# block swap
sw=sp.zeros(8)
for i in range(4):
 sw[i,4+i]=1; sw[4+i,i]=1
gens=[n1,n2,sw]
for M in gens:
 assert M.T*G*M==G and M.det() in (1,-1)
print('n1^2=n2^2=sw^2=I:',n1*n1==sp.eye(8),n2*n2==sp.eye(8),sw*sw==sp.eye(8))
print('sw n1 sw = n2:',sw*n1*sw==n2)
# group generated order 8
I=sp.eye(8); key=lambda M: tuple(M)
Gset={key(I)}
changed=True
while changed:
 changed=False
 for kA in list(Gset):
  A=sp.Matrix(8,8,kA)
  for g in gens:
   B=A*g; kB=key(B)
   if kB not in Gset: Gset.add(kB); changed=True
print('|subgroup|',len(Gset),'|kernel intersection| check diag signs not in W(A4)^2? abstract map image all order8')
# discriminant forms comparison T
# qA4 basis coeff 2/5 each; T gives q_H(x,y)=xy/5
T=sp.Matrix([[1,2],[2,1]])
print('T mod5 det',T.det()%5)
for u,v in [(1,0),(0,1),(1,1),(2,1)]:
 x=T[0,0]*u+T[0,1]*v; y=T[1,0]*u+T[1,1]*v
 print((u,v),'qH(T)=',x*y%5,'target 2u²+2v²=',(2*u*u+2*v*v)%5)
