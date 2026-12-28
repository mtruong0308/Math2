from fractions import Fraction as Fr
from krein import *
def P(sign): return mat([[1,0],[0,0]] if sign=='+' else [[0,0],[0,1]])
ETA2 = mat([[1,0],[0,-1]])
def hyp(t):
    a=(t+Fr(1)/t)/2; b=(t-Fr(1)/t)/2; return (GQ(a),GQ(b))
def lamproj(u):
    a,b=u; return mat([[a*a,-a*b],[a*b,-b*b]])
def fam(u):
    Q=lamproj(u); return [Q, msub(mident(2),Q)]
SECTOR=[P('+'),P('-')]
B3i = mat([[Fr(5,3),Fr(-4,3)],[Fr(-4,3),Fr(5,3)]])
Q3 = fam(hyp(Fr(3)))
M = Machine(ETA2, [("measure",Q3,"post"),("gate",B3i),("measure",SECTOR,"acc")], 0, [0], "nontriv eq probe")
print("Q3[0] =", Q3[0])
print("audit:", M.audit())
print("W:", M.weights())
print("L_post =", M.L_post()); print("L_acc =", M.L_acc())
print("equal L:", meq(M.L_post(), M.L_acc()))
