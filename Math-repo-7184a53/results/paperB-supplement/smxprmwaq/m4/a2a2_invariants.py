#!/usr/bin/env python3
"""Invariants and fixed-lattice forms for the four N-classes of sections of A2+A2."""
import contextlib,io,runpy
import sympy as sp
from sympy.matrices.normalforms import smith_normal_decomp
with contextlib.redirect_stdout(io.StringIO()):
    ns=runpy.run_path('a2a2_sections.py')
ff=ns['ff']; pairs=ns['pairs']; orbits=ns['orbits']; G=sp.Matrix(ns['G'])
def tr(M): return sum(M[i][i] for i in range(4))
def sat_fixed(M):
    bs=(sp.Matrix(M)-sp.eye(4)).nullspace()
    if not bs: return sp.zeros(4,0)
    V=sp.Matrix.hstack(*bs); den=sp.ilcm(*[sp.denom(x) for x in V]); V=V*den
    r=V.rank(); S,U,Vr=smith_normal_decomp(V); return sp.Matrix(U.inv()[:,:r])
def fixed_form(M):
    B=sat_fixed(M)
    if B.cols==0:return (0,None,None)
    H=B.T*G*B; return (B.cols,H.tolist(),int(H.det()))
for oi,orb in enumerate(orbits):
    A,B=pairs[orb[0]]
    print('class',oi,'size',len(orb),'stab',36//len(orb))
    print(' A=',A)
    print(' B=',B)
    elems=[ns['I4'],A,ff.mat_mul(A,A),ff.mat_mul(ff.mat_mul(A,A),A),B,ff.mat_mul(A,B),ff.mat_mul(ff.mat_mul(A,A),B),ff.mat_mul(ff.mat_mul(ff.mat_mul(A,A),A),B)]
    print(' traces [1,A,A2,A3,B,AB,A2B,A3B]=',[tr(E) for E in elems])
    print(' fixed H form',fixed_form_inter if False else '')
    # intersection all
    import sympy as sp
    Ms=[sp.Matrix(A)-sp.eye(4),sp.Matrix(B)-sp.eye(4)]
    eq=sp.Matrix(sp.Matrix.vstack(*Ms)); print(' fixed rank H=',4-eq.rank())
    print(' fixed B form',fixed_form(B))
    print(' fixed AB form',fixed_form(ff.mat_mul(A,B)))
