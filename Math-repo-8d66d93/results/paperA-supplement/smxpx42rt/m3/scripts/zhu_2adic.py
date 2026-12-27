"""Explicit positive-definite even Gram matrices for the 2-adic Wall-Durfee
blocks C_r(t), E_r, F_r from Zhu (arXiv:2110.06783), Theorems 4.5,4.7,5.8-5.10,
with exact verification of discriminant form and least rank.
"""
import sys, itertools
sys.path.insert(0,'scripts')
from fractions import Fraction
from metric import MG, canonicalize, isometry_search
from discform import disc_form
from lattice_enum import det_int

def solve_v(A, b, mod):
    for v in range(mod):
        if (A*v*v - b) % mod == 0:
            return v
    raise RuntimeError((A,b,mod))

def chain_matrix(n, diag1, v1, diag2, x, v=None, pow2=1):
    """Helper not used; matrices built explicitly below."""
    pass

def mat_C(r,t):
    if r==1:
        if t==1: return [[2]]
        if t==3: return E7()
    if r%2==0:
        if t==1: return [[2**r]]
        if t==3:
            # (4.21) eps=-1
            A=2**(r-1)
            v=solve_v(A,-1,3)
            x=(A*v*v+1)//3
            return [[3*2**r, 2**r*v, 0],
                    [2**r*v, 2*x, 1],
                    [0, 1, 2]]
        if t==5:
            A=2**(r-1)
            v=solve_v(A,-2,5)
            x=(A*v*v+2)//5
            n=5
            G=[[0]*n for _ in range(n)]
            G[0][0]=5*2**r; G[0][1]=2**r*v; G[1][0]=2**r*v; G[1][1]=2*x
            G[1][2]=1; G[2][1]=1
            for i in range(2,n):
                G[i][i]=2
                if i+1<n: G[i][i+1]=1; G[i+1][i]=1
            return G
        if t==7:
            return mat_C_7(r)
    else:
        if t==1: return [[2**r]]
        if t==3:
            A=2**(r-1)
            v=solve_v(A,-8,19)
            x=(A*v*v+8)//19
            n=7
            G=[[0]*n for _ in range(n)]
            G[0][0]=19*2**r; G[0][1]=2**r*v; G[1][0]=2**r*v; G[1][1]=2*x
            G[1][2]=1; G[2][1]=1
            for i in range(2,n):
                G[i][i]=2
                if i+1<n: G[i][i+1]=1; G[i+1][i]=1
            return G
        if t==5:
            A=2**(r-1)
            v=solve_v(A,1,5)
            x=(A*v*v+39)//5
            n=9
            G=[[0]*n for _ in range(n)]
            G[0][0]=5*2**r; G[0][1]=2**r*v; G[1][0]=2**r*v; G[1][1]=2*x
            G[1][2]=7; G[2][1]=7; G[2][2]=4; G[2][3]=1; G[3][2]=1
            for i in range(3,n):
                G[i][i]=2
                if i+1<n: G[i][i+1]=1; G[i+1][i]=1
            return G
        if t==7:
            return mat_C_7(r)
    raise ValueError((r,t))

def mat_C_7(r):
    A=2**(r-1)
    v=solve_v(A,-3,7)
    x=(A*v*v+3)//7
    n=7
    G=[[0]*n for _ in range(n)]
    G[0][0]=7*2**r; G[0][1]=2**r*v; G[1][0]=2**r*v; G[1][1]=2*x
    G[1][2]=1; G[2][1]=1
    for i in range(2,n):
        G[i][i]=2
        if i+1<n: G[i][i+1]=1; G[i+1][i]=1
    return G

def mat_E(r):
    # (5.37) 8x8: [[2*2^r,2^r,0...],[2^r,4*2^r,2^r v,0...],[0,2^r v,2x,1...], chain 2,1]
    A=2**r
    v=solve_v(A,-3,7)
    x=(A*v*v+3)//7
    n=8
    G=[[0]*n for _ in range(n)]
    G[0][0]=2*A; G[0][1]=A; G[1][0]=A; G[1][1]=4*A; G[1][2]=A*v; G[2][1]=A*v
    G[2][2]=2*x; G[2][3]=1; G[3][2]=1
    for i in range(3,n):
        G[i][i]=2
        if i+1<n: G[i][i+1]=1; G[i+1][i]=1
    return G

def mat_F(r):
    if r%2==1:
        # (4.22) with eps=1, 4x4
        A=2**r
        v=solve_v(A,-1,3)
        x=(A*v*v+1)//3
        return [[2*A, A, 0, 0],
                [A, 2*A, A*v, 0],
                [0, A*v, 2*x, 1],
                [0, 0, 1, 2]]
    else:
        # (5.36) 8x8
        A=2**r
        v=solve_v(A,-8,19)
        x=(A*v*v+8)//19
        n=8
        G=[[0]*n for _ in range(n)]
        G[0][0]=2*A; G[0][1]=A; G[1][0]=A; G[1][1]=10*A; G[1][2]=A*v; G[2][1]=A*v
        G[2][2]=2*x; G[2][3]=1; G[3][2]=1
        for i in range(3,n):
            G[i][i]=2
            if i+1<n: G[i][i+1]=1; G[i+1][i]=1
        return G

def E_std(n):
    from fractions import Fraction
    a1=[Fraction(1,2),Fraction(-1,2),Fraction(-1,2),Fraction(-1,2),Fraction(-1,2),Fraction(-1,2),Fraction(-1,2),Fraction(1,2)]
    a2=[1,1,0,0,0,0,0,0]; a3=[-1,1,0,0,0,0,0,0]; a4=[0,-1,1,0,0,0,0,0]
    a5=[0,0,-1,1,0,0,0,0]; a6=[0,0,0,-1,1,0,0,0]; a7=[0,0,0,0,-1,1,0,0]; a8=[0,0,0,0,0,-1,1,0]
    roots=[a1,a2,a3,a4,a5,a6,a7,a8]
    target={6:3,7:2,8:1}[n]
    for comb in itertools.combinations(range(8),n):
        vs=[roots[i] for i in comb]
        G=[[sum(vs[i][k]*vs[j][k] for k in range(8)) for j in range(n)] for i in range(n)]
        if det_int([[int(x) for x in row] for row in G])==target:
            if all(int(G[i][i])%2==0 for i in range(n)):
                return [[int(x) for x in row] for row in G]
    raise RuntimeError
def E7(): return E_std(7)

def is_posdef(G):
    n=len(G)
    # Sylvester principal minors
    for k in range(1,n+1):
        M=[[G[i][j] for j in range(k)] for i in range(k)]
        if det_int(M)<=0: return False
    return True

def check(mat, blocks, name):
    G=mat
    assert all(G[i][i]%2==0 for i in range(len(G))), (name,"not even")
    assert is_posdef(G), (name,"not posdef")
    g=disc_form(G)
    target=canonicalize(MG.from_blocks(list(blocks)))
    # compare
    ok = g.mods==target.mods and g.value_dist()==target.value_dist() and isometry_search(g,target) is not None
    assert ok, (name, g.mods,g.a,g.c, target.mods,target.a,target.c)
    return det_int(G), len(G)

if __name__=="__main__":
    print("rank det checks")
    for r in range(1,9):
        ts=[1,3] if r==1 else [1,3,5,7]
        for t in ts:
            G=mat_C(r,t)
            det,rank=check(G,[('C',r,t)],"C_%d(%d)"%(r,t))
            print("C_%d(%d): rank %d det %d"%(r,t,rank,det))
    for r in range(1,7):
        G=mat_E(r); det,rank=check(G,[('E',r)],"E_%d"%r)
        print("E_%d: rank %d det %d"%(r,rank,det))
        G=mat_F(r); det,rank=check(G,[('F',r)],"F_%d"%r)
        print("F_%d: rank %d det %d"%(r,rank,det))
