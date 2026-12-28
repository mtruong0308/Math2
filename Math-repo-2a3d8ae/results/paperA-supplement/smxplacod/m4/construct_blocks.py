import sys, itertools
sys.path.insert(0,'.')
import sympy as sp
from fractions import Fraction
from lattice import lattice_mg, signature, det
from metric import MG, isometry_search

A2=[[2,1],[1,2]]

def blockdiag(*mats):
    n=sum(len(m) for m in mats)
    G=[[0]*n for _ in range(n)]
    off=0
    for M in mats:
        m=len(M)
        for i in range(m):
            for j in range(m): G[off+i][off+j]=M[i][j]
        off+=m
    return G

def overlattice_index3(G, sign_shift=False):
    """G even integral, det divisible by 9? find isotropic w order 3 in L*/L: w=l/3 with G l=0 mod3, q=0.
    Return Gram matrix in basis e1..e_{n-1}, w (replacing last basis vector)."""
    n=len(G)
    sols=[]
    for l in itertools.product(range(3), repeat=n):
        if all(v==0 for v in l): continue
        Gl=[sum(G[i][j]*l[j] for j in range(n)) for i in range(n)]
        if any(v % 3 for v in Gl): continue
        qnum=sum(l[i]*Gl[i] for i in range(n))
        if qnum % 18 == 0:
            sols.append(l)
    if not sols: return None
    l=sols[0]
    # basis: e_0,...,e_{n-2}, w=l/3
    rows=[[1 if i==j else 0 for j in range(n)] for i in range(n-1)]
    rows.append([sp.Rational(l[i],3) for i in range(n)])
    B=sp.Matrix(rows); Gm=sp.Matrix(G)
    Gnew=B*Gm*B.T
    assert all(sp.Rational(Gnew[i,j]).q==1 for i in range(n) for j in range(n))
    return [[int(Gnew[i,j]) for j in range(n)] for i in range(n)], sols

def realize_C3(r):
    """Explicit even lattice with discriminant form C_r(3)=(Z/2^r, 3x^2/2^{r+1}).
    L = [3*2^r] (+) (+/- A2); glue index 3 to kill 3-part.
    sign: r even -> +A2; r odd -> -A2.  signature = 1 +/- 2."""
    B1=[[3*(2**r)]]
    s = 1 if r % 2 == 0 else -1
    B2=[[s*A2[i][j] for j in range(2)] for i in range(2)]
    G=blockdiag(B1,B2)
    res=overlattice_index3(G)
    if res is None: return None
    Gnew,sols=res
    return Gnew

if __name__=="__main__":
    print("=== C_r(t) explicit lattices ===")
    for r in range(1,9):
        # C_r(1) = [2^r], C_r(7) = [-2^r]
        for t,G in [(1,[[2**r]]),(7,[[-2**r]])]:
            mg=lattice_mg([[2**r]] if t==1 else [[-2**r]])
            T=MG.from_blocks([('C',r,t)])
            print("C_%d(%d): G=%s sig=%s c=%s match=%s"%(r,t,G,signature(G)[0],mg.gauss_c()[0], mg.mods==T.mods and mg.value_dist()==T.value_dist()))
        res=realize_C3(r)
        if res is None:
            print("C_%d(3): FAILED gluing"%r); continue
        G=res
        mg=lattice_mg(G); T=MG.from_blocks([('C',r,3)])
        print("C_%d(3): det=%d sig=%s c=%s mods=%s match=%s G=%s"%(r,det(G),signature(G)[0],mg.gauss_c()[0],mg.mods, mg.mods==T.mods and mg.value_dist()==T.value_dist(), G))
        # C_r(5) = -C_r(3)
        Gneg=[[-x for x in row] for row in G]
        mg2=lattice_mg(Gneg); T5=MG.from_blocks([('C',r,5)])
        print("C_%d(5): -G sig=%s c=%s match=%s"%(r,signature(Gneg)[0],mg2.gauss_c()[0], mg2.mods==T5.mods and mg2.value_dist()==T5.value_dist()))
