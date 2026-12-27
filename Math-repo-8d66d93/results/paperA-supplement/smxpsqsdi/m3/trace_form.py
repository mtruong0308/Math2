"""Trace discriminant form (A_T, q_T) of a Hermitian lattice over Z_2[i].

Given H (n x n Hermitian over Z_2[i]), M = R^n with R=Z_2[i].
T(x,y) = Tr_{K/Q_2}(h(x,y)) = h(x,y)+h(y,x), a symmetric Z_2-bilinear form on M
(rank 2n over Z_2).  It is even: T(x,x) = 2 h(x,x) in 2 Z_2.
A_T = M^T/M with M^T = {x in M⊗Q_2 : T(x,M) ⊂ Z_2} = (1/2) M^*,
q_T(x) = T(x,x)/2 mod Z_2 = h(x,x) mod Z_2.
We compute the Gram matrix of T in the Z_2-basis {e_j, i e_j}, then its
discriminant form exactly, and its Brown invariant.
"""
from fractions import Fraction
import math, cmath
from itertools import product
from fqm import mod1
from z2i import HermitianLattice, gmul, gadd, gconj, gzero, det as gdet, adjugate, v2_int

# integer/rational matrix helpers
def matmul(A,B):
    n=len(A); m=len(B[0]); p=len(B)
    return [[sum(A[i][k]*B[k][j] for k in range(p)) for j in range(m)] for i in range(n)]
def matinv(A):
    n=len(A)
    # Gaussian elimination over Fraction
    M=[[Fraction(A[i][j]) for j in range(n)]+[Fraction(1 if i==j else 0) for j in range(n)] for i in range(n)]
    for c in range(n):
        piv=None
        for r in range(c,n):
            if M[r][c]!=0: piv=r; break
        assert piv is not None
        M[c],M[piv]=M[piv],M[c]
        pv=M[c][c]
        M[c]=[x/pv for x in M[c]]
        for r in range(n):
            if r!=c and M[r][c]!=0:
                fac=M[r][c]
                M[r]=[M[r][j]-fac*M[c][j] for j in range(2*n)]
    return [row[n:] for row in M]
def det_frac(A):
    n=len(A); A=[[Fraction(x) for x in row] for row in A]; d=Fraction(1)
    for c in range(n):
        piv=None
        for r in range(c,n):
            if A[r][c]!=0: piv=r; break
        if piv is None: return Fraction(0)
        if piv!=c: A[c],A[piv]=A[piv],A[c]; d=-d
        d*=A[c][c]; pv=A[c][c]
        for r in range(c+1,n):
            fac=A[r][c]/pv
            for j in range(c,n): A[r][j]-=fac*A[c][j]
    return d

def trace_gram(H):
    """H: n x n Hermitian matrix over Z_2[i] (entries pairs of Fractions/ints).
    Return 2n x 2n symmetric integer/rational matrix T in basis e_0, i e_0, e_1, i e_1, ..."""
    n=len(H)
    def h(x,y):
        # x,y in R^n represented as list of pairs (a,b) Fractions; h(x,y)=x^* H y
        s=gzero()
        for i in range(n):
            for j in range(n):
                s=gadd(s, gmul(gmul(gconj((Fraction(x[i][0]),Fraction(x[i][1]))), H[i][j]),
                                (Fraction(y[j][0]),Fraction(y[j][1]))))
        return s
    basis=[]
    for j in range(n):
        e=[(0,0)]*n; e[j]=(1,0); basis.append(e)
        ie=[(0,0)]*n; ie[j]=(0,1); basis.append(ie)
    T=[[Fraction(0)]*(2*n) for _ in range(2*n)]
    for a in range(2*n):
        for b in range(2*n):
            z=h(basis[a],basis[b])
            T[a][b]=z[0]  # Tr(z)=2 Re(z); but T(x,y)=h(x,y)+h(y,x)=2Re h(x,y)
            # we store T(x,y) = Tr h(x,y) = 2 Re h(x,y)
            T[a][b]=2*z[0]
    return T

def disc_form_even_Z2(T):
    """T: N x N symmetric matrix over Z_2 with even diagonal (N even).
    Return (q dict on A_T, k) where |A_T| = 2^k, k = v_2(det T)."""
    N=len(T)
    D=det_frac(T)
    assert D.denominator==1
    Dint=int(D); k=v2_int(Dint)
    m=2**k
    if k==0:
        return {tuple([0]*N):Fraction(0)}, 0
    Tinv=matinv(T)
    adj=[[int(Tinv[i][j]*Dint) for j in range(N)] for i in range(N)]
    # generators: column j of adj with preimage n = e_j
    gens=[]
    for j in range(N):
        a=tuple(adj[i][j]%m for i in range(N))
        n=tuple(1 if i==j else 0 for i in range(N))
        gens.append((a,n))
    # BFS closure of A_T = image(adj) mod m, tracking n mod m
    zero=tuple([0]*N)
    seen={zero: zero}
    frontier=[zero]
    while frontier:
        cur=frontier.pop()
        ncur=seen[cur]
        for a,n in gens:
            nxt=tuple((cur[i]+a[i])%m for i in range(N))
            if nxt not in seen:
                seen[nxt]=tuple((ncur[i]+n[i])%m for i in range(N))
                frontier.append(nxt)
    # q(x) = T(x,x)/2 with x = adj n / D = n^T adj n / (2 D)
    Dodd=Dint//(2**k)
    modq=1<<(k+1)
    inv=pow(Dodd % modq, -1, modq)
    q={}
    for a,nvec in seen.items():
        s=sum(nvec[i]*adj[i][j]*nvec[j] for i in range(N) for j in range(N))
        num=(s % modq)*inv % modq
        q[a]=Fraction(num, modq)
    return q, k

def brown_of_dict(q):
    els=list(q.keys())
    z=sum(cmath.exp(2j*math.pi*float(q[a])) for a in els)
    tau=z/math.sqrt(len(els))
    if abs(abs(tau)-1)>1e-5: return None, tau, len(els)
    c=int(round(cmath.phase(tau)/(2*math.pi)*8))%8
    return c, tau, len(els)

def s_of_herm(H):
    """Witt invariant s(h) in Z/4 = sum of eps(a_i) mod 4 for a diagonalization.
    We use: s = n - 2*delta, delta=1 iff det(h) is in the non-norm class (-1 mod 4 unit part)."""
    n=len(H)
    D=gdet([[(Fraction(x[0]),Fraction(x[1])) for x in row] for row in H])
    Dint=int(D[0]); k=v2_int(Dint); u=(Dint//(2**k)) % 4
    # u = 1 or 3 mod 4; norm class iff u == 1 mod 4
    delta = 0 if u%4==1 else 1
    return (n - 2*delta) % 4, n, k, u

if __name__=="__main__":
    tests = [
        ("identity rank1 <1>", [[(1,0)]]),
        ("<3>", [[(3,0)]]),
        ("<2>", [[(2,0)]]),
        ("<4>", [[(4,0)]]),
        ("<8>", [[(8,0)]]),
        ("diag(1,1)", [[(1,0),(0,0)],[(0,0),(1,0)]]),
        ("hyperbolic plane", [[(0,0),(1,0)],[(1,0),(0,0)]]),
        ("diag(1,2)", [[(1,0),(0,0)],[(0,0),(2,0)]]),
        ("diag(1,3)", [[(1,0),(0,0)],[(0,0),(3,0)]]),
        ("[[1,2],[2,2]]", [[(1,0),(2,0)],[(2,0),(2,0)]]),
        ("[[2,1+i],[1-i,2]]", [[(2,0),(1,1)],[(1,-1),(2,0)]]),
    ]
    for name,H in tests:
        Hf=[[(Fraction(x[0]),Fraction(x[1])) for x in row] for row in H]
        T=trace_gram(Hf)
        # check T even, symmetric
        N=len(T)
        assert all(T[i][j]==T[j][i] for i in range(N) for j in range(N))
        assert all(T[i][i].denominator==1 and int(T[i][i])%2==0 for i in range(N))
        # check det T = (-4)^n * det(H)^2
        D_H=gdet(Hf)[0]
        D_T=det_frac(T)
        n=len(H)
        assert D_T == 4**n * D_H*D_H, (name,D_T,4**n*D_H*D_H)
        if N<=6:  # enumeration feasible
            q,k=disc_form_even_Z2(T)
            c,tau,order=brown_of_dict(q)
            s,nn,kk,u=s_of_herm(Hf)
            print(f"{name}: n={nn}, v2(det H)={kk}, s={s}, 2s={(2*s)%8}; |A_T|={order}, c(A_T)={c}, tau={tau:.3f}")
