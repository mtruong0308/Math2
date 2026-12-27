#!/usr/bin/env python3
"""Compute (det, real spinor norm) character profiles of the accepted
explicit sections for L5+U (extended by identity on a further U).
Uses exact integer matrices and spinor_norm.spinor_sign.
"""
import sympy as sp
from spinor_norm import spinor_sign

Gplus=sp.Matrix([[0,5,0,0],[5,0,0,0],[0,0,0,1],[0,0,1,0]])
J=sp.Matrix([[2,0,0,1],[0,-2,1,0],[0,-5,2,0],[-5,0,0,-2]])
B=sp.Matrix([[0,1,0,0],[1,0,0,0],[0,0,0,-1],[0,0,-1,0]])
JB=sp.Matrix([[2,0,0,1],[0,-2,1,0],[-5,0,0,-2],[0,-5,2,0]])
BB=sp.Matrix([[0,1,0,0],[1,0,0,0],[0,0,-1,0],[0,0,0,-1]])
JC=sp.Matrix([[2,0,0,1],[0,-2,1,0],[5,0,0,2],[0,5,-2,0]])
BC=sp.Matrix([[0,1,0,0],[1,0,0,0],[0,0,1,0],[0,0,0,1]])
def check(M,name):
    assert sp.simplify(M.T*Gplus*M-Gplus)==sp.zeros(4,4), name
    return M
pairs={'A':(J,B),'B':(JB,BB),'C':(JC,BC)}
# generators of Q=D8: d=diag(2,3) mod5, S=swap.
for typ,(X,Y) in pairs.items():
    X=check(X,typ+' J'); Y=check(Y,typ+' B')
    assert X**4==sp.eye(4) and Y**2==sp.eye(4) and Y*X*Y==X.inv()
    print('type',typ)
    for nm,M in [('J',X),('B',Y)]:
        print(' ',nm,'det=',int(M.det()),'sn_R sign=',spinor_sign(M,Gplus),
              'order=', next(k for k in range(1,9) if M**k==sp.eye(4)))
    # Character pair on d (image of J) and S (image of B):
    print('  chi(d)=(det,sn)=',(int(X.det()),spinor_sign(X,Gplus)),
          ' chi(S)=',(int(Y.det()),spinor_sign(Y,Gplus)))
# Extend by identity on additional U^2 (two U summands), character unchanged.
# Check all 4 character values of D8 are homomorphisms: det(B)= etc and J^4, B^2, relation.
