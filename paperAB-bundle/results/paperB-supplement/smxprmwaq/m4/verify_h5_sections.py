#!/usr/bin/env python3
from fractions import Fraction
import sympy as sp
G=sp.Matrix([[0,5,0,0],[5,0,0,0],[0,0,0,1],[0,0,1,0]])
I=sp.eye(4)
J0=sp.Matrix([[2,0,0,1],[0,-2,1,0],[0,-5,2,0],[-5,0,0,-2]])
B0=sp.Matrix([[0,1,0,0],[1,0,0,0],[0,0,0,-1],[0,0,-1,0]])
# O(U) block S and -S
def Ublock(Q):
 return sp.Matrix([[1,0,0,0],[0,1,0,0],[0,0,Q[0,0],Q[0,1]],[0,0,Q[1,0],Q[1,1]]])
S=sp.Matrix([[0,1],[1,0]])
N2=Ublock(S)
N3=Ublock(-S)
# Type B: J=diag(I,S)J0, B=B0 diag(I,S)
J1=N2*J0; B1=B0*N2
# Type C
J2=N3*J0; B2=B0*N3

def check(name,J,B):
 print('===',name,'===')
 print('J=',J.tolist())
 print('B=',B.tolist())
 assert J.T*G*J==G and B.T*G*B==G
 assert J**4==I and B*B==I
 assert B*J*B==J**-1
 # quotient action top-left mod5
 print('J top-left mod5',[[int(J[0,0])%5,int(J[0,1])%5],[int(J[1,0])%5,int(J[1,1])%5]])
 print('B top-left mod5',[[int(B[0,0])%5,int(B[0,1])%5],[int(B[1,0])%5,int(B[1,1])%5]])
 elems=[I,J,J**2,J**3,B,J*B,J**2*B,J**3*B]
 print('traces (1,J,J2,J3,B,JB,J2B,J3B):',[sp.trace(E) for E in elems])
 # fixed rank whole H
 K=sp.Matrix.vstack(J-I,B-I)
 print('fixed rank H:',4-K.rank())
 # individual B, JB fixed Gram determinant
 from sympy.matrices.normalforms import smith_normal_decomp
 def info(A):
  bs=(sp.Matrix(A)-sp.eye(4)).nullspace()
  if not bs: return (0,None)
  V=sp.Matrix.hstack(*bs); den=sp.ilcm(*[sp.denom(x) for x in V]); V=V*den
  r=V.rank(); ss,U,Vr=smith_normal_decomp(sp.Matrix(V)); Bas=sp.Matrix(U.inv()[:,:r])
  H=Bas.T*G*Bas
  return (Bas.cols,H.tolist(),sp.factor(H.det()))
 print('fixed B:',info(B))
 print('fixed JB:',info(J*B))
for name,J,B in [('Type A',J0,B0),('Type B',J1,B1),('Type C',J2,B2)]: check(name,J,B)
