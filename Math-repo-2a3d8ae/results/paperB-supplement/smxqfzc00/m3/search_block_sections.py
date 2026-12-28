#!/usr/bin/env python3
"""Search the finite block-gauge family of sections of L5+U and record
their (det,sn_R) character profiles.  All matrices exact integers.

Gplus = diag(5U, U).  A block multiplication by diag(I_2,A), A in O(U),
does not change the discriminant action.  We filter pairs (J',B') satisfying
the D8 relations and preserving Gplus, starting from the accepted section.
"""
import itertools, sympy as sp
from spinor_norm import spinor_sign

G=sp.Matrix([[0,5,0,0],[5,0,0,0],[0,0,0,1],[0,0,1,0]])
J0=sp.Matrix([[2,0,0,1],[0,-2,1,0],[0,-5,2,0],[-5,0,0,-2]])
B0=sp.Matrix([[0,1,0,0],[1,0,0,0],[0,0,0,-1],[0,0,-1,0]])
I4=sp.eye(4); I2=sp.eye(2)
U2=sp.Matrix([[0,1],[1,0]])
# O(U) = {±I, ±swap}
OU=[A for s1 in (1,-1) for s2 in (1,-1) for A in [s1*I2, s1*U2]]
# dedupe
OU=[]
for s1 in (1,-1):
    for M in (I2,U2):
        M2=s1*M
        if all(M2!=X for X in OU): OU.append(M2)
print("O(U) order",len(OU))
def blk(A): return sp.diag(1,1)+sp.zeros(2,2) # placeholder
def diagU(A):
    M=sp.zeros(4,4); M[0,0]=M[1,1]=1; M[2,2]=A[0,0];M[2,3]=A[0,1];M[3,2]=A[1,0];M[3,3]=A[1,1]; return M
OU4=[diagU(A) for A in OU]

def ok(M): return sp.simplify(M.T*G*M-G)==sp.zeros(4,4)
# Candidate J' = L J0 R with L,R in OU4; B' = L2 B0 R2
Js=[]; seen=set()
for L in OU4:
    for R in OU4:
        M=L*J0*R
        if not ok(M): continue
        key=tuple(M)
        if key in seen: continue
        seen.add(key); Js.append(M)
print("distinct J candidates:",len(Js))
Bs=[]; seen=set()
for L in OU4:
    for R in OU4:
        M=L*B0*R
        if not ok(M): continue
        key=tuple(M)
        if key in seen: continue
        seen.add(key); Bs.append(M)
print("distinct B candidates:",len(Bs))
# filter pairs forming D8, and whose projected mod5 action is d,S (automatic from block gauge)
pairs=[]
for J in Js:
    if J**4 != I4: continue
    for B in Bs:
        if B**2==I4 and B*J*B==J.inv() and J*B != B*J: # nonabelian D8
            pairs.append((J,B))
print("D8 pairs:",len(pairs))
profs={}
for J,B in pairs:
    p=(int(J.det()),spinor_sign(J,G),int(B.det()),spinor_sign(B,G))
    profs[p]=profs.get(p,0)+1
print("distinct (det J,sn J,det B,sn B) profiles:",len(profs))
for p,c in sorted(profs.items()): print(" ",p,"count",c)
