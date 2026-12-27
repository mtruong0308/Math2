import itertools, math
from fractions import Fraction
import sympy as sp

# Enumerate even rank-3 Gram matrices with small entries, det = ±4 (2-elementary k=2)
def det3(G):
    return (G[0][0]*(G[1][1]*G[2][2]-G[1][2]**2)
            - G[0][1]*(G[0][1]*G[2][2]-G[1][2]*G[0][2])
            + G[0][2]*(G[0][1]*G[1][2]-G[1][1]*G[0][2]))
def adj3(G):
    # adjugate computed as det * inverse
    M=sp.Matrix(G)
    return M.adjugate()
def is_even(G):
    return all(G[i][i]%2==0 for i in range(3))
def signature(G):
    M=sp.Matrix(G)
    ev=list(M.eigenvals().keys())
    # count positive/negative via sympy
    d=M.det()
    return M.eigenvals()

# search diagonal-ish and small
sols={}
for a in range(1,5):
  for d in range(-5,6):
    for f in range(-5,6):
      for b in range(-4,5):
        for c in range(-4,5):
          for e in range(-4,5):
            G=[[2*a,b,c],[b,2*d,e],[c,e,2*f]]
            D=det3(G)
            if D not in (4,-4): continue
            if 2*d==0: continue
            # check all diagonal nonzero? allow zeros
            # Minkowski reduction: skip non-reduced? just classify by isometry via brute force later
            key=tuple(sorted(tuple(sorted(row)) for row in G))
            sols.setdefault((D,key),G)
print(len(sols))
# check which are 2-elementary: 2*adj(G) entries divisible by |det|
for (D,key),G in sols.items():
    A=adj3(G)
    ok=all((2*A[i,j]) % abs(D)==0 for i in range(3) for j in range(3))
    if ok:
        M=sp.Matrix(G)
        print("G=",G,"det",D,"eigs",M.eigenvals())
