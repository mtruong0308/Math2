"""Exact check that E8 and U are even unimodular, so adding them preserves disc form
and hence leaves s_min and tau unchanged (as functions of the discriminant form)."""
import sys, os, json
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import sympy as sp
from sympy.matrices.normalforms import smith_normal_form
from cyc import lattice_discriminant_form

U=[[0,1],[1,0]]
E8=[[2,-1,0,0,0,0,0,0],
    [-1,2,-1,0,0,0,0,0],
    [0,-1,2,-1,0,0,0,0],
    [0,0,-1,2,-1,0,0,0],
    [0,0,0,-1,2,-1,0,-1],
    [0,0,0,0,-1,2,-1,0],
    [0,0,0,0,0,-1,2,0],
    [0,0,0,0,-1,0,0,2]]
lines=[]
for name,G in [('U',U),('E8',E8)]:
    M=sp.Matrix(G)
    det=int(M.det())
    even=all(int(G[i][i])%2==0 for i in range(len(G)))
    S=smith_normal_form(M)
    diag=[abs(int(S[i,i])) for i in range(len(G))]
    lines.append(f"{name}: rank={len(G)}, det={det}, even={even}, SNF diag={diag}, unimodular={diag==[1]*len(G)}")
    assert even and diag==[1]*len(G)
    ldf=lattice_discriminant_form(G)
    lines.append(f"  discriminant form: {ldf}")
# explicit A1, A2, <8> rank1 examples
for name,G in [('A1',[[2]]),('A2',[[2,-1],[-1,2]]),('<8>',[[8]])]:
    ldf=lattice_discriminant_form(G)
    lines.append(f"{name}: det={int(sp.Matrix(G).det())}, discriminant form={ldf}")
open('certificate_stabilisation.txt','w').write('\n'.join(lines)+'\n')
print('\n'.join(lines))
