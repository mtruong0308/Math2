#!/usr/bin/env python3
from itertools import product
from fractions import Fraction
from collections import Counter,defaultdict
import finite_forms as ff

I2=ff.eye(2); I4=ff.eye(4)
C=((2,-1),(-1,2))

def block_diag(A,B):
    return tuple(tuple((A[i][j] if i<2 and j<2 else B[i-2][j-2] if i>=2 and j>=2 else 0) for j in range(4)) for i in range(4))
def block_swap(A,B):
    # cols first block B? Matrix [[0,A],[B,0]] maps (x1,x2) -> (A x2, B x1)
    return tuple(tuple((A[i][j-2] if i<2 and j>=2 else B[i-2][j] if i>=2 and j<2 else 0) for j in range(4)) for i in range(4))

def gen_O_A2():
    s1=((-1,1),(0,1)); s2=((1,0),(1,-1)); neg=((-1,0),(0,-1))
    return ff.closure([s1,s2,neg],2)
OA2=gen_O_A2()
print('|O(A2)|',len(OA2),OA2)
assert len(OA2)==12

def gen_O_L():
    els=[]
    for A in OA2:
        for B in OA2:
            els.append(block_diag(A,B))
            els.append(block_swap(A,B))
    return sorted(set(els))
OL=gen_O_L()
print('|O(A2+A2)|',len(OL))
assert len(OL)==288
G=tuple(tuple(2 if i==j else 0 for j in range(0)) for i in range(0)) # dummy
G=((2,-1,0,0),(-1,2,0,0),(0,0,2,-1),(0,0,-1,2))
for M in OL: assert ff.preserves(M,G)

def quotient_class(k):
    # k in Z^4, class in (Z/3)^2 relative to e1 in each A2 block; k0-k1 mod3
    return ((k[0]-k[1])%3,(k[2]-k[3])%3)

def pi_matrix(M):
    # action on dual k is M^{-T}; compute M^{-1} via integer since det ±1
    # use ff inverse through cofactors
    n=4
    d=ff.det(M)
    Cof=[[0]*n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            minor=[[M[r][c] for c in range(n) if c!=j] for r in range(n) if r!=i]
            Cof[j][i]=((-1)**(i+j))*ff.det(minor)
    Minv=tuple(tuple(x//d for x in row) for row in Cof)
    MT=ff.mat_T(Minv) # M^{-T}
    # columns image of classes basis s1=(1,0,0,0)? Class vector corresponds k? To get matrix in s-basis, evaluate action on reps k where quotient_class(k)=e1,e2.
    # rep for class (1,0): k=(1,0,0,0); class e2: k=(0,0,1,0)
    reps=[(1,0,0,0),(0,0,1,0)]
    cols=[]
    for k in reps:
        kp=tuple(sum(MT[i][j]*k[j] for j in range(4)) for i in range(4))
        cols.append(quotient_class(kp))
    # matrix columns cols[0],cols[1]
    return ((cols[0][0]%3,cols[1][0]%3),(cols[0][1]%3,cols[1][1]%3))

pi={M:pi_matrix(M) for M in OL}
imgs=set(pi.values())
print('image size',len(imgs),'images',sorted(imgs))
# Aut Q list
autQ=ff.aut_diag_form(3)
assert imgs==set(autQ)
N=[M for M in OL if pi[M]==((1,0),(0,1))]
print('|N|=',len(N))
# group memberships convenient
OLset=set(OL); Nset=set(N)
# generators
r=((0,2),(1,0)); s=((0,1),(1,0))
print('orders r,s',ff.mod_order(r,3),ff.mod_order(s,3))
pre_r=[M for M in OL if pi[M]==r]
pre_s=[M for M in OL if pi[M]==s]
print('pre sizes',len(pre_r),len(pre_s))

def minv(M): return ff.inv_int_unimod(M) if hasattr(ff,'inv_int_unimod') else None
# define local inv
def invu(M):
    n=len(M); d=ff.det(M)
    Cof=[[0]*n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            minor=[[M[r][c] for c in range(n) if c!=j] for r in range(n) if r!=i]
            Cof[j][i]=((-1)**(i+j))*ff.det(minor)
    return tuple(tuple(x//d for x in row) for row in Cof)

pairs=[]
for A in pre_r:
    if ff.mat_pow(A,4)!=I4: continue
    Ainv=invu(A)
    for B in pre_s:
        if ff.mat_mul(B,B)!=I4: continue
        if ff.mat_mul(ff.mat_mul(B,A),B)==Ainv:
            pairs.append((A,B))
print('num sections |Z1|=',len(pairs))
assert len(set(pairs))==len(pairs)

# N-conjugacy orbits
unseen=set(range(len(pairs)))
orbits=[]
while unseen:
    i=min(unseen); A,B=pairs[i]
    orb=set()
    for n in N:
        ni=invu(n)
        Ap=ff.mat_mul(ff.mat_mul(n,A),ni)
        Bp=ff.mat_mul(ff.mat_mul(n,B),ni)
        j=pairs.index((Ap,Bp))
        orb.add(j)
    orbits.append(sorted(orb))
    unseen-=orb
print('num N-orbits',len(orbits),'sizes',[len(o) for o in orbits])
# stabilizers
print('C_N sizes',[len(N)//len(o) for o in orbits])

# invariants: trace, charpoly perhaps; fixed rank
def trace(M): return sum(M[i][i] for i in range(len(M)))
def fixed_rank(A,B):
    # rank over Q of intersection ker(A-I), ker(B-I): stack equations and rank
    import sympy as sp
    rows=[]
    for M in (A,B):
        for i in range(4):
            row=[M[i][j]-(1 if i==j else 0) for j in range(4)]
            if any(row): rows.append(row)
    if not rows: return 4
    return 4-sp.Matrix(rows).rank()
def charpoly(M):
    import sympy as sp
    x=sp.symbols('x')
    return str(sp.Matrix(M).charpoly(x).as_expr())
def fixed_signature(A,B,G=G):
    # rational basis ker, compute restriction signature via sympy eigen or diagonalization
    import sympy as sp
    Ms=[sp.Matrix(A)-sp.eye(4),sp.Matrix(B)-sp.eye(4)]
    # put equations stack, nullspace
    eq=sp.Matrix(sp.Matrix.vstack(*[m for m in Ms]))
    basis=eq.nullspace()
    if not basis: return (0,0,0)
    # columns basis
    V=sp.Matrix.hstack(*basis)
    H=V.T*sp.Matrix(G)*V
    # symmetric rational matrix signature via sympy eigenvals (exact algebraic real)
    ev=list(H.eigenvals().keys())
    pos=sum(1 for z in ev if sp.N(z)>0); neg=sum(1 for z in ev if sp.N(z)<0)
    # multiplicities
    pos=sum(H.eigenvals()[z] for z in H.eigenvals() if sp.N(z)>0)
    neg=sum(H.eigenvals()[z] for z in H.eigenvals() if sp.N(z)<0)
    return (len(basis),int(pos),int(neg))

print('\nOrbit reps invariants:')
for oi,orb in enumerate(orbits):
    i=orb[0]; A,B=pairs[i]
    print('orbit',oi,'size',len(orb),'tr(A)=',trace(A),'tr(B)=',trace(B),'fixed_rank',fixed_rank(A,B),'fixedsig',fixed_signature(A,B),'charA',charpoly(A),'charB',charpoly(B))
    # all traces of D8 elements maybe
    # D8 elements r^i s^j
    print('  matrices A=',A,'B=',B)

# Q action on H1? compute via conjugating complements by lifts of q? use O(L) action on N-orbits under conjugation by g with pi(g)=q.
# Actually complement conjugacy by any g in OL; orbit on N-classes. Compute all OL orbits on pairs (using conjugation) to confirm.
unseen=set(range(len(pairs)))
Oorb=[]
while unseen:
    i=min(unseen); A,B=pairs[i]; o=set()
    for g in OL:
        gi=invu(g)
        Ap=ff.mat_mul(ff.mat_mul(g,A),gi); Bp=ff.mat_mul(ff.mat_mul(g,B),gi)
        if (Ap,Bp) in pairs:
            o.add(pairs.index((Ap,Bp)))
        else:
            # π(g) may not center Q, pair is section of conjugate quotient; not in pairs relative fixed r,s
            pass
    Oorb.append(sorted(o)); unseen-=o
print('\nOL orbit sizes among fixed-quotient pairs (only g centralizing quotient generators):',[len(o) for o in Oorb], 'num',len(Oorb))
