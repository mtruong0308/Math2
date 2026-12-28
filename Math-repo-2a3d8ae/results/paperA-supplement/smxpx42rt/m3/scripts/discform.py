"""Compute discriminant form (A_L, q_L) of an even integral Gram matrix G
as an MG object, using an integer Smith normal form with tracked column
operations V:  U G V = S diagonal, so L*/L = V S^{-1} Z^n / Z^n,
and q(V S^{-1} k) = (V S^{-1}k)^T G (V S^{-1}k)/2 mod 1.
"""
import sys, itertools
sys.path.insert(0,'scripts')
from fractions import Fraction
from math import gcd
from metric import MG, canonicalize

def snf_track_V(G):
    """Return (diag, V) with U G V = diag(S), V unimodular integer."""
    n = len(G)
    A = [[int(x) for x in row] for row in G]
    V = [[1 if i==j else 0 for j in range(n)] for i in range(n)]
    def swap_rows(i,j):
        A[i],A[j]=A[j],A[i]
    def swap_cols(i,j):
        for r in range(n):
            A[r][i],A[r][j]=A[r][j],A[r][i]
            V[r][i],V[r][j]=V[r][j],V[r][i]
    def add_row(i,j,q):  # row_i += q row_j
        for c in range(n): A[i][c]+=q*A[j][c]
    def add_col(i,j,q):  # col_i += q col_j  (A <- A E, V <- V E)
        for r in range(n):
            A[r][i]+=q*A[r][j]
            V[r][i]+=q*V[r][j]
    for k in range(n):
        # find pivot
        piv=None
        for i in range(k,n):
            for j in range(k,n):
                if A[i][j]!=0:
                    piv=(i,j); break
            if piv: break
        if piv is None:
            return [0]*n, V
        swap_rows(k,piv[0]); swap_cols(k,piv[1])
        changed=True
        while changed:
            changed=False
            # reduce column k below
            for i in range(k+1,n):
                if A[i][k]!=0:
                    q = A[i][k] // A[k][k]
                    if q: add_row(i,k,-q)
                    if A[i][k]!=0:
                        swap_rows(i,k); changed=True; break
            if changed: continue
            # reduce row k to the right
            for j in range(k+1,n):
                if A[k][j]!=0:
                    q = A[k][j] // A[k][k]
                    if q: add_col(j,k,-q)
                    if A[k][j]!=0:
                        swap_cols(j,k); changed=True; break
        # clear row/col below using exact division
        for i in range(k+1,n):
            assert A[i][k]==0
        for j in range(k+1,n):
            assert A[k][j]==0
    diag=[A[i][i] for i in range(n)]
    # fix signs: if diag negative, multiply row by -1 (A only; V unaffected)
    for i in range(n):
        if diag[i] < 0:
            for c in range(n): A[i][c]=-A[i][c]
            diag[i]=-diag[i]
    return diag, V

def matinv_int_det(G):
    import sympy as sp
    Gm=sp.Matrix(G)
    return Gm.inv()

def disc_form(G):
    """Canonicalized MG of (L*/L, q), q(x)=(x,x)/2 mod 1."""
    n=len(G)
    diag, V = snf_track_V(G)
    assert all(d>0 for d in diag), (G,diag)
    import sympy as sp
    Gm = sp.Matrix(G)
    Ginv = Gm.inv()
    # generator i is x_i = (1/d_i) * V[:,i], fractional coordinates mod 1
    def gen(i):
        d=diag[i]
        return tuple(Fraction(V[r][i], d) % 1 for r in range(n))
    gens=[gen(i) for i in range(n)]
    def add(x,y): return tuple((x[r]+y[r]) % 1 for r in range(n))
    def qval(x):
        s = sum(sp.Rational(x[r]) * G[r][c] * sp.Rational(x[c]) for r in range(n) for c in range(n)) / 2
        return Fraction(int(sp.numer(sp.nsimplify(s))), int(sp.denom(sp.nsimplify(s)))) % 1
    # keep only mods>1
    idx=[i for i in range(n) if diag[i]>1]
    mods=tuple(diag[i] for i in idx)
    if not idx:
        return MG((),())
    a=[]
    for i in idx:
        m=diag[i]
        qv=qval(gens[i])
        av=qv*m*m
        assert av.denominator==1
        a.append(int(av)%(m*m))
    c={}
    for ii in range(len(idx)):
        for jj in range(ii+1,len(idx)):
            i,j=idx[ii],idx[jj]
            g=gcd(diag[i],diag[j])
            bv=(qval(add(gens[i],gens[j]))-qval(gens[i])-qval(gens[j]))%1
            cv=bv*g
            assert cv.denominator==1
            c[(ii,jj)]=int(cv)%g
    mg=MG(mods,tuple(a),c)
    assert mg.is_nondegenerate(), (G, mg.mods, mg.a, mg.c)
    return canonicalize(mg)

if __name__=="__main__":
    tests = {
      'A1': [[2]],
      'A2': [[2,-1],[-1,2]],
      'A3': [[2,-1,0],[-1,2,-1],[0,-1,2]],
      'D4': [[2,-1,0,0],[-1,2,-1,-1],[0,-1,2,0],[0,-1,0,2]],
    }
    for name,G in tests.items():
        g=disc_form(G)
        print(name,"mods",g.mods,"a",g.a,"c",g.c,"gauss",g.gauss_c()[0])
    G=[[-24,0,-8],[0,2,1],[-8,1,-2]]
    g=disc_form(G)
    print("C3(5) Gram det",__import__('lattice_enum').det_int(G),"disc",g.mods,g.a,g.c,"c",g.gauss_c()[0])
    g40=disc_form([[40]])
    print("<40>",g40.mods,g40.a,g40.c,"c",g40.gauss_c()[0])
