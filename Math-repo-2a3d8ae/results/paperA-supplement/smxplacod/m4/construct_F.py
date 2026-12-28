import sys, itertools
sys.path.insert(0,'.')
import sympy as sp
from fractions import Fraction
from lattice import lattice_mg, signature, det
from metric import MG

A2=[[2,1],[1,2]]
def blockdiag(A,B):
    n=len(A); m=len(B)
    G=[[0]*(n+m) for _ in range(n+m)]
    for i in range(n):
        for j in range(n): G[i][j]=A[i][j]
    for i in range(m):
        for j in range(m): G[n+i][n+j]=B[i][j]
    return G

def realize_F(s, sign=1):
    Bs = [[2**s * A2[i][j] for j in range(2)] for i in range(2)]
    B2 = [[sign*A2[i][j] for j in range(2)] for i in range(2)]
    G = blockdiag(Bs, B2)
    # l in {0,1,2}^4 with G l = 0 mod 3; w=l/3 in L*; order 3; q=l^T G l /18 = 0 mod 1
    sols=[]
    for l in itertools.product(range(3), repeat=4):
        if all(v==0 for v in l): continue
        Gl = [sum(G[i][j]*l[j] for j in range(4)) for i in range(4)]
        if any(v % 3 for v in Gl): continue
        qnum = sum(l[i]*Gl[i] for i in range(4))  # l^T G l
        # q = qnum/18 mod 1
        if qnum % 18 == 0:
            sols.append(l)
    if not sols: return None
    l = sols[0]
    # basis: e1,e2,e3,w=l/3  (matrix rows)
    B = sp.Matrix([[1 if i==j else 0 for j in range(4)] for i in range(3)] + [[sp.Rational(l[i],3) for i in range(4)]])
    Gm = sp.Matrix(G)
    Gnew = B * Gm * B.T
    assert all(sp.Rational(Gnew[i,j]).q == 1 for i in range(4) for j in range(4))
    entries = [[int(Gnew[i,j]) for j in range(4)] for i in range(4)]
    return entries, sols

if __name__ == "__main__":
    for s in range(1,7):
        done=False
        for sign in [1,-1]:
            res = realize_F(s, sign)
            if res is None: continue
            Gnew, sols = res
            mg = lattice_mg(Gnew)
            F = MG.from_blocks([('F',s)])
            okF = mg.mods==F.mods and mg.value_dist()==F.value_dist()
            print("s=%d sign=%d det=%d sig=%s mods=%s a=%s c=%s isF=%s" % (s,sign,det(Gnew),signature(Gnew),mg.mods,mg.a,mg.c,okF))
            if okF:
                print("   Gram:",Gnew)
                done=True; break
        if not done: print("s=",s,"FAILED")
