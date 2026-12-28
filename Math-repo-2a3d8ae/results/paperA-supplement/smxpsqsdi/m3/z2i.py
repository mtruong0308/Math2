"""Exact Hermitian lattices over R = Z_2[i] (Gaussian integers, 2-adic).

We represent H as an n x n Hermitian matrix over Z[i] (entries Gaussian integers).
H = H^* where * is conjugate transpose (i -> -i).
M = R^n, M^* = H^{-1} R^n, A = M^*/M, q(x) = h(x,x) mod Z_2.
All arithmetic exact (Fractions); the 2-adic valuation of det H is k,
|A| = 2^{2k}.  We compute A as a finite group via the image of adj(H) mod 2^k.
"""
from fractions import Fraction
import math, cmath
from itertools import product

# Gaussian rational arithmetic: (a,b) = a + b i
def gadd(x,y): return (x[0]+y[0], x[1]+y[1])
def gsub(x,y): return (x[0]-y[0], x[1]-y[1])
def gmul(x,y): return (x[0]*y[0]-x[1]*y[1], x[0]*y[1]+x[1]*y[0])
def gconj(x): return (x[0], -x[1])
def gdiv(x,y):
    den = y[0]*y[0]+y[1]*y[1]
    return ((x[0]*y[0]+x[1]*y[1])/den, (x[1]*y[0]-x[0]*y[1])/den)
def ginv(y): return gdiv((Fraction(1),Fraction(0)), y)
def gzero(): return (Fraction(0),Fraction(0))
def gone(): return (Fraction(1),Fraction(0))
def gi(): return (Fraction(0),Fraction(1))

def mat_mul(A,B):
    n=len(A); m=len(B[0]); p=len(B)
    C=[[gzero() for _ in range(m)] for _ in range(n)]
    for i in range(n):
        for j in range(m):
            s=gzero()
            for k in range(p):
                s=gadd(s, gmul(A[i][k],B[k][j]))
            C[i][j]=s
    return C

def mat_conj_transpose(A):
    n=len(A); m=len(A[0])
    return [[gconj(A[j][i]) for j in range(n)] for i in range(m)]

def det(A):
    n=len(A)
    if n==1: return A[0][0]
    if n==2: return gsub(gmul(A[0][0],A[1][1]), gmul(A[0][1],A[1][0]))
    # Bareiss / expansion
    s=gzero()
    for j in range(n):
        minor=[[A[r][c] for c in range(n) if c!=j] for r in range(1,n)]
        term=gmul(A[0][j], det(minor))
        if j%2==0: s=gadd(s,term)
        else: s=gsub(s,term)
    return s

def adjugate(A):
    n=len(A)
    if n==1: return [[gone()]]
    C=[[gzero() for _ in range(n)] for _ in range(n)]
    for i in range(n):
        for j in range(n):
            minor=[[A[r][c] for c in range(n) if c!=j] for r in range(n) if r!=i]
            cof = det(minor)
            if (i+j)%2==1: cof = (-cof[0], -cof[1])
            C[j][i]=cof
    return C

def v2_int(D):
    # D nonzero integer
    D=abs(D); k=0
    while D%2==0:
        D//=2; k+=1
    return k

class HermitianLattice:
    def __init__(self, H):
        """H: n x n matrix of Gaussian integers (pairs of ints or Fractions)."""
        self.n=len(H)
        self.H=[[(Fraction(x[0]),Fraction(x[1])) for x in row] for row in H]
        # check Hermitian
        for i in range(self.n):
            for j in range(self.n):
                assert self.H[i][j]==gconj(self.H[j][i]), (i,j)
        self.D = det(self.H)
        assert self.D[1]==0, "det must be rational (fixed by conjugation)"
        self.Dint=int(self.D[0])
        assert self.D[0]==self.Dint
        assert self.Dint!=0
        self.k=v2_int(self.Dint)
        self.Dodd=self.Dint//(2**self.k)  # odd integer (may be negative)
        self.adj=adjugate(self.H)
        # A = image of adj mod 2^k inside (Z[i]/2^k)^n, coordinates (a,b) mod 2^k
        self.mod=2**self.k

    def A_elements(self):
        """Return list of representatives (tuple of (a,b) in Z/2^k) of A = image(adj) mod 2^k."""
        if self.k==0: return [tuple((0,0) for _ in range(self.n))]
        m=self.mod
        # generators: columns of adj, each coordinate is Gaussian integer
        gens=[]
        for j in range(self.n):
            g=[]
            for i in range(self.n):
                z=self.adj[i][j]
                g.append((int(z[0])%m, int(z[1])%m))
            gens.append(tuple(g))
            # multiply by i: (a,b) -> (-b,a)
            gi_=tuple(((-b)%m, a%m) for (a,b) in g)
            gens.append(gi_)
        # close under addition
        seen={tuple((0,0) for _ in range(self.n))}
        frontier=[tuple((0,0) for _ in range(self.n))]
        while frontier:
            cur=frontier.pop()
            for g in gens:
                nxt=tuple(((cur[i][0]+g[i][0])%m, (cur[i][1]+g[i][1])%m) for i in range(self.n))
                if nxt not in seen:
                    seen.add(nxt); frontier.append(nxt)
        return sorted(seen)

    def q_from_rep(self, a):
        """a in A represented as (a_i,b_i) = (adj z)_i mod 2^k.
        q = Dodd * Re( z^* adj(H) z ) / 2^k mod 1, but z is determined mod 2^k up to
        changes; we instead compute q on the image element directly:
        if a = adj z mod 2^k, x = z? We must recover z; easier: q(x) = z^* adj z * Dodd / 2^k
        where a = adj z mod 2^k.  Since adj may not be invertible mod 2^k, use any z with adj z = a.
        Here we brute-force search z in (Z[i]/2^k)^n for a preimage."""
        raise NotImplementedError

    def preimages(self):
        """Map each element a of A to a representative z in (Z[i]/2^k)^n with adj z = a mod 2^k."""
        m=self.mod
        if self.k==0: return {tuple((0,0) for _ in range(self.n)): tuple((0,0) for _ in range(self.n))}
        # enumerate z in (Z[i]/m)^n (could be large; only for small k)
        pre={}
        # adj entries are Gaussian integers
        for z in product(*[[(a,b) for a in range(m) for b in range(m)] for _ in range(self.n)]):
            # compute adj*z mod m
            out=[]
            for i in range(self.n):
                s0=0; s1=0
                for j in range(self.n):
                    Aij=self.adj[i][j]
                    zj=z[j]
                    # (A0+iA1)(z0+i z1)
                    s0 += int(Aij[0])*zj[0] - int(Aij[1])*zj[1]
                    s1 += int(Aij[0])*zj[1] + int(Aij[1])*zj[0]
                out.append((s0%m, s1%m))
            out=tuple(out)
            if out not in pre:
                pre[out]=z
        return pre

    def q_values(self):
        """Return dict element -> q value (Fraction mod 1) in Q_2/Z_2.
        q(a) = Dodd * Re( z^* adj z ) / 2^k  where a = adj z mod 2^k.
        Re(z^* adj z) = sum_{i,j} conj(z_i) adj_{ij} z_j  (real)."""
        pre=self.preimages()
        m=self.mod
        out={}
        for a,z in pre.items():
            if self.k==0:
                out[a]=Fraction(0); continue
            # compute s = z^* adj z  (Gaussian rational, should be real integer)
            s=gzero()
            for i in range(self.n):
                for j in range(self.n):
                    s=gadd(s, gmul(gmul(gconj((Fraction(z[i][0]),Fraction(z[i][1]))), self.adj[i][j]),
                                     (Fraction(z[j][0]),Fraction(z[j][1]))))
            assert s[1]==0, s
            val=Fraction(self.Dodd)*s[0]/m
            val=val-math.floor(val)
            out[a]=val
        return out

    def report(self):
        A=self.A_elements()
        q=self.q_values() if self.k<=4 else None
        print(f"rank {self.n}, det {self.Dint}, k={self.k}, |A|={2**(2*self.k)} (enumerated {len(A)})")
        if q is None: return
        vals=sorted(set(q.values()))
        print("  q values:", vals)
        # polar form and radical
        elems=list(q.keys())
        def add(a,b):
            return tuple(((a[i][0]+b[i][0])%self.mod if self.k>0 else 0,
                          (a[i][1]+b[i][1])%self.mod if self.k>0 else 0) for i in range(self.n))
        rad=[]
        for a in elems:
            ok=True
            for b in elems:
                bval=q[add(a,b)]-q[a]-q[b]
                bval=bval-math.floor(bval)
                if bval!=0:
                    ok=False; break
            if ok: rad.append(a)
        print("  |radical of polar| =", len(rad), " (A order", len(elems),")")
        # gauss sum
        z=sum(cmath.exp(2j*math.pi*float(q[a])) for a in elems)
        print("  |sum e^{2pi i q}| / sqrt|A| =", abs(z)/math.sqrt(len(elems)), " sum =", z)

def diag(entries):
    n=len(entries)
    H=[[gzero() for _ in range(n)] for _ in range(n)]
    for i,e in enumerate(entries):
        H[i][i]=(Fraction(e),Fraction(0))
    return H

if __name__=="__main__":
    print("=== rank 1 H=(2^k) ===")
    for k in range(0,5):
        L=HermitianLattice(diag([2**k]))
        L.report()
    print("=== H=[[1,2],[2,2]] ===")
    HermitianLattice([[ (1,0),(2,0)],[(2,0),(2,0)]]).report()
    print("=== H=[[2,1+i],[1-i,2]] ===")
    HermitianLattice([[(2,0),(1,1)],[(1,-1),(2,0)]]).report()
    print("=== identity rank 2 ===")
    HermitianLattice(diag([1,1])).report()
    print("=== identity rank 1 ===")
    HermitianLattice(diag([1])).report()
