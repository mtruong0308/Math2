"""Verify the exact correspondence:
  unimodular symmetric forms over Z/4  <->  nonsingular Z/4-valued quadratic forms on F_2^m
  <->  finite quadratic modules (A,q) with A=(Z/2)^m,
preserving the Brown invariant.  Enumeration for m=1,2,3."""
from itertools import product
from fractions import Fraction
import cmath, math
from fqm import FQM, mod1
import mod4

def all_vectors(m): return list(product([0,1], repeat=m))

def is_quadratic_Z4(Q, m):
    # Q: dict/tuple on F_2^m -> Z/4; check Q(0)=0 and B(x,y)=(Q(x+y)-Q(x)-Q(y))/2 mod 2
    # is bilinear (equivalently Q(x+y+z)-... cocycle)
    vecs=all_vectors(m)
    def add(x,y): return tuple((x[i]+y[i])%2 for i in range(m))
    if Q[tuple([0]*m)]%4 != 0: return None
    # define B for basis
    basis=[tuple(1 if i==j else 0 for j in range(m)) for i in range(m)]
    B=[[0]*m for _ in range(m)]
    for i in range(m):
        for j in range(m):
            eij=add(basis[i],basis[j])
            val=Q[eij]-Q[basis[i]]-Q[basis[j]]
            if val%2!=0: return None
            B[i][j]=(val//2)%2
    # check Q(x)=sum x_i Q(e_i) + sum_{i<j} x_i x_j * 2 B_ij mod 4
    for x in vecs:
        s=sum(x[i]*Q[basis[i]] for i in range(m))
        for i in range(m):
            for j in range(i+1,m):
                s+=x[i]*x[j]*2*B[i][j]
        if s%4 != Q[x]%4: return None
    return B

def det2(B,m):
    # determinant over F_2
    A=[row[:] for row in B]; d=1
    for c in range(m):
        piv=None
        for r in range(c,m):
            if A[r][c]%2: piv=r; break
        if piv is None: return 0
        if piv!=c: A[c],A[piv]=A[piv],A[c]
        for r in range(c+1,m):
            if A[r][c]%2:
                A[r]=[(A[r][j]+A[c][j])%2 for j in range(m)]
    return 1

for m in (1,2,3):
    vecs=all_vectors(m)
    matched=0; mismatches=0; browns=set(); bycount={}
    # enumerate Q values on nonzero vectors
    nonz=[v for v in vecs if any(v)]
    for vals in product(range(4), repeat=len(nonz)):
        Q={tuple([0]*m):0}
        for v,val in zip(nonz,vals): Q[v]=val
        B=is_quadratic_Z4(Q,m)
        if B is None: continue
        if det2(B,m)==0: continue
        # finite quadratic module (A,q=Q/4) on (Z/2)^m
        # FQM: invs=[1]*m, a_i = Q(e_i)/4, b_ij = (Q(e_i+e_j)-Q(e_i)-Q(e_j))/4 = B_ij/2
        a=[Fraction(Q[tuple(1 if i==j else 0 for j in range(m))],4) for i in range(m)]
        b={}
        for i in range(m):
            for j in range(i+1,m):
                if B[i][j]%2: b[(i,j)]=Fraction(1,2)
        F=FQM([1]*m,a,b)
        c=F.brown()[0]
        # symmetric H over Z/4: H_ii = Q(e_i) mod 4, H_ij = B_ij (0/1) mod 2 -> choose 0/1
        H=[[0]*m for _ in range(m)]
        for i in range(m):
            H[i][i]=Q[tuple(1 if j==i else 0 for j in range(m))]%4
        for i in range(m):
            for j in range(i+1,m):
                H[i][j]=B[i][j]%2; H[j][i]=B[i][j]%2
        # check H mod 2 nondegenerate (det odd)
        # compute Brown invariant of H via mod4
        beta,modG,expG,G=mod4.brown_Z4_identity(H,m)
        if beta is None:
            print("unexpected degenerate H",m,Q,H); mismatches+=1; continue
        if beta==c: matched+=1
        else:
            mismatches+=1
            print("MISMATCH",m,Q,c,beta,H)
        browns.add(c); bycount[c]=bycount.get(c,0)+1
    print(f"m={m}: matched={matched}, mismatches={mismatches}, brown values={sorted(browns)}, counts={bycount}")
