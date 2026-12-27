"""Explicit even positive definite Gram matrices realizing each s_min value 0..12."""
import sys, json
sys.path.insert(0,'scripts')
from fractions import Fraction
from discform import disc_form
from metric import canonicalize
from smin_data import data_of, smin_data
from smin_certificate import smin_formula
from lattice_enum import det_int

def charpoly_det_positive(G):
    # Sylvester criterion exact leading principal minors >0
    n=len(G)
    if n==0: return True
    Gf=[[Fraction(x) for x in row] for row in G]
    for k in range(1,n+1):
        # determinant kxk
        M=[row[:k] for row in Gf[:k]]
        d=Fraction(1)
        # bareiss
        A=[r[:] for r in M]
        sign=1; prev=Fraction(1)
        for c in range(k-1):
            if A[c][c]==0: return False
            for r in range(c+1,k):
                for cc in range(c+1,k):
                    A[r][cc]=(A[r][cc]*A[c][c]-A[r][c]*A[c][cc])/prev
            prev=A[c][c]
        if A[k-1][k-1] <= 0: return False
    return True

def A(n):
    return [[2 if i==j else (-1 if abs(i-j)==1 else 0) for j in range(n)] for i in range(n)]
def D(n):
    # standard D_n Cartan
    vecs=[]
    for i in range(n-1):
        v=[0]*n; v[i]=1; v[i+1]=-1; vecs.append(v)
    v=[0]*n; v[n-2]=1; v[n-1]=1; vecs.append(v)
    return [[sum(vecs[i][k]*vecs[j][k] for k in range(n)) for j in range(n)] for i in range(n)]
def E6():
    # Bourbaki E6 Cartan: chain 1-3-4-5-6 plus 2 attached to 3? use E8 simple roots subset giving det3
    # use standard E8 roots and subset from library script? brute force combinations of E8 simple roots
    from fractions import Fraction as F
    import itertools
    a1=[F(1,2),F(-1,2),F(-1,2),F(-1,2),F(-1,2),F(-1,2),F(-1,2),F(1,2)]
    a2=[1,1,0,0,0,0,0,0]; a3=[-1,1,0,0,0,0,0,0]; a4=[0,-1,1,0,0,0,0,0]
    a5=[0,0,-1,1,0,0,0,0]; a6=[0,0,0,-1,1,0,0,0]; a7=[0,0,0,0,-1,1,0,0]; a8=[0,0,0,0,0,-1,1,0]
    roots=[a1,a2,a3,a4,a5,a6,a7,a8]
    target={6:3,7:2}[6]
    for comb in itertools.combinations(range(8),6):
        vs=[roots[i] for i in comb]
        G=[[sum(vs[i][k]*vs[j][k] for k in range(8)) for j in range(6)] for i in range(6)]
        if all(x.denominator==1 for row in G for x in row):
            Gi=[[int(x) for x in row] for row in G]
            if det_int(Gi)==3: return Gi
    raise RuntimeError
def E7():
    from fractions import Fraction as F
    import itertools
    a1=[F(1,2),F(-1,2),F(-1,2),F(-1,2),F(-1,2),F(-1,2),F(-1,2),F(1,2)]
    a2=[1,1,0,0,0,0,0,0]; a3=[-1,1,0,0,0,0,0,0]; a4=[0,-1,1,0,0,0,0,0]
    a5=[0,0,-1,1,0,0,0,0]; a6=[0,0,0,-1,1,0,0,0]; a7=[0,0,0,0,-1,1,0,0]; a8=[0,0,0,0,0,-1,1,0]
    roots=[a1,a2,a3,a4,a5,a6,a7,a8]
    for comb in itertools.combinations(range(8),7):
        vs=[roots[i] for i in comb]
        G=[[sum(vs[i][k]*vs[j][k] for k in range(8)) for j in range(7)] for i in range(7)]
        if all(x.denominator==1 for row in G for x in row):
            Gi=[[int(x) for x in row] for row in G]
            if det_int(Gi)==2: return Gi
    raise RuntimeError

def blockdiag(mats):
    n=sum(len(M) for M in mats)
    G=[[0]*n for _ in range(n)]
    off=0
    for M in mats:
        k=len(M)
        for i in range(k):
            for j in range(k):
                G[off+i][off+j]=M[i][j]
        off+=k
    return G

E6G=E6(); E7G=E7()

def main():
    E6G=E6(); E7G=E7()
    mats={
     0: [],
     1: [[2]],
     2: A(2),
     3: A(3),
     4: D(4),
     5: D(5),
     6: E6G,
     7: E7G,
     8: D(8),
     9: blockdiag([D(8),A(1)]),
     10: blockdiag([D(8),A(2)]),
     11: blockdiag([D(8),A(3)]),
     12: blockdiag([D(8),D(4)]),
     13: blockdiag([D(8),[[2,-1,-1,-1,-1],[-1,2,0,-1,-1],[-1,0,2,-1,-1],[-1,-1,-1,6,-2],[-1,-1,-1,-2,58]]]),
    }
    out={}
    for s,G in mats.items():
        n=len(G)
        assert all(G[i][j]==G[j][i] for i in range(n) for j in range(n))
        assert all(G[i][i]%2==0 for i in range(n))
        # evenity: all entries integers, diagonals even
        assert all(isinstance(x,int) for row in G for x in row)
        pos=charpoly_det_positive(G)
        det=det_int(G) if n else 1
        if n:
            mg=canonicalize(disc_form(G))
            d=data_of(mg); sf=smin_formula(mg)[0]
            print(f"s={s:2d} rank={n:2d} det={det:4d} posdef={pos} disc_mods={mg.mods} disc_a={mg.a} c={d['c']} formula_smin={sf}")
            assert pos and all(G[i][i]%2==0 for i in range(n))
            assert sf==s, (s,sf)
            out[s]={'rank':n,'det':det,'G':G,'mods':list(mg.mods),'a':list(mg.a),'c':d['c']}
        else:
            print("s= 0 rank= 0 det=   1 posdef=True trivial")
            out[0]={'rank':0,'det':1,'G':[],'mods':[],'a':[],'c':0}
    json.dump(out,open('work/explicit_lattices.json','w'),indent=1)
    print("OK all values 0..12 verified")

if __name__=="__main__":
    main()
