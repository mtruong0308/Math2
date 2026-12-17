"""Generic exact Hermitian lattices over Z_p[i] (p odd) or Z_2[omega] (unramified),
and over Z_2[i], with Fraction arithmetic.  Computes A = M^*/M and q."""
from fractions import Fraction
import math, cmath
from itertools import product

def mod1(x):
    x=Fraction(x); return x-math.floor(x)

# ---------- generic Gaussian rationals (for Z_p[i]) ----------
def gadd(x,y): return (x[0]+y[0], x[1]+y[1])
def gsub(x,y): return (x[0]-y[0], x[1]-y[1])
def gmul(x,y): return (x[0]*y[0]-x[1]*y[1], x[0]*y[1]+x[1]*y[0])
def gconj(x): return (x[0], -x[1])
def gdiv(x,y):
    den=y[0]*y[0]+y[1]*y[1]
    return ((x[0]*y[0]+x[1]*y[1])/den, (x[1]*y[0]-x[0]*y[1])/den)
def gzero(): return (Fraction(0),Fraction(0))
def gone(): return (Fraction(1),Fraction(0))

def det_g(A, mul, add, sub, zero):
    n=len(A)
    if n==1: return A[0][0]
    s=zero()
    for j in range(n):
        minor=[[A[r][c] for c in range(n) if c!=j] for r in range(1,n)]
        term=mul(A[0][j], det_g(minor, mul, add, sub, zero))
        if j%2==0: s=add(s,term)
        else: s=sub(s,term)
    return s

def adj_g(A, mul, add, sub, zero, neg):
    n=len(A)
    if n==1: return [[ (Fraction(1),Fraction(0)) if isinstance(A[0][0], tuple) else Fraction(1) ]]
    C=[[zero() for _ in range(n)] for _ in range(n)]
    for i in range(n):
        for j in range(n):
            minor=[[A[r][c] for c in range(n) if c!=j] for r in range(n) if r!=i]
            cof=det_g(minor, mul, add, sub, zero)
            if (i+j)%2==1: cof=neg(cof)
            C[j][i]=cof
    return C

def vp_int(D,p):
    D=abs(D); k=0
    while D%p==0:
        D//=p; k+=1
    return k

class HermLatticePi:
    """Hermitian lattice over Z_p[i], p odd. H entries Gaussian integer pairs (int,int)."""
    def __init__(self,H,p):
        self.p=p; self.n=len(H)
        mul=gmul; add=gadd; sub=gsub; zero=gzero
        self.H=[[(Fraction(x[0]),Fraction(x[1])) for x in row] for row in H]
        for i in range(self.n):
            for j in range(self.n):
                assert self.H[i][j]==gconj(self.H[j][i])
        D=det_g(self.H,mul,add,sub,zero)
        assert D[1]==0
        self.Dint=int(D[0]); self.k=vp_int(self.Dint,p)
        self.Dunit=self.Dint//(p**self.k)
        self.mod=p**self.k
        self.adj=adj_g(self.H,mul,add,sub,zero,lambda z:(-z[0],-z[1]))
    def elements(self):
        """A = image(adj) mod p^k in (Z[i]/p^k)^n, plus a preimage z for each."""
        m=self.mod
        if self.k==0:
            z=tuple((0,0) for _ in range(self.n))
            return {tuple((0,0) for _ in range(self.n)): z}
        pre={}
        # enumerate z mod p^k (small p,k)
        R=[(a,b) for a in range(m) for b in range(m)]
        for z in product(R, repeat=self.n):
            out=[]
            for i in range(self.n):
                s0=0; s1=0
                for j in range(self.n):
                    Aij=self.adj[i][j]
                    zj=z[j]
                    s0 += int(Aij[0])*zj[0]-int(Aij[1])*zj[1]
                    s1 += int(Aij[0])*zj[1]+int(Aij[1])*zj[0]
                out.append((s0%m, s1%m))
            out=tuple(out)
            if out not in pre: pre[out]=z
        return pre
    def q_dict(self):
        pre=self.elements(); m=self.mod; p=self.p
        # unit inverse mod p^k
        inv=pow(self.Dunit % m, -1, m) if m>1 else 1
        out={}
        for a,z in pre.items():
            if self.k==0:
                out[a]=Fraction(0); continue
            s=(Fraction(0),Fraction(0))
            for i in range(self.n):
                for j in range(self.n):
                    zi=(Fraction(z[i][0]),Fraction(z[i][1]))
                    zj=(Fraction(z[j][0]),Fraction(z[j][1]))
                    s=gadd(s,gmul(gmul(gconj(zi),self.adj[i][j]),zj))
            assert s[1]==0, s
            # q = Dunit^{-1} * s0 / p^k mod 1
            num=Fraction(int(s[0])%m)
            val=Fraction((int(num)*inv)%m, m) if m>1 else Fraction(0)
            out[a]=val
        return out
    def report(self):
        q=self.q_dict()
        elems=list(q.keys())
        vals=sorted(set(q.values()))
        # radical
        def add(a,b):
            return tuple(((a[i][0]+b[i][0])%self.mod,(a[i][1]+b[i][1])%self.mod) for i in range(self.n))
        rad=[]
        for a in elems:
            if all(mod1(q[add(a,b)]-q[a]-q[b])==0 for b in elems):
                rad.append(a)
        z=sum(cmath.exp(2j*math.pi*float(q[a])) for a in elems)
        tau=z/math.sqrt(len(elems)) if elems else 1
        return dict(order=len(elems), values=vals, radical=len(rad), sum=z, tau=tau)

# ---------- unramified R = Z_2[omega], omega^2+omega+1=0 ----------
# elements a + b omega, pairs of Fractions; sigma(a+b w) = a + b w^2 = (a-b) - b w
def wadd(x,y): return (x[0]+y[0], x[1]+y[1])
def wsub(x,y): return (x[0]-y[0], x[1]-y[1])
def wmul(x,y):
    a,b=x; c,d=y
    # (a+bw)(c+dw) = ac + (ad+bc)w + bd w^2 = ac + (ad+bc)w + bd(-1-w)
    return (a*c - b*d, a*d + b*c - b*d)
def wconj(x):
    a,b=x
    # sigma(w)=-1-w: a + b(-1-w) = (a-b) + (-b)w
    return (a-b, -b)
def wzero(): return (Fraction(0),Fraction(0))
def wone(): return (Fraction(1),Fraction(0))

class HermUnram:
    """Hermitian lattice over R = Z_2[omega], omega^2+omega+1=0, conjugation.
    H entries pairs (a,b) of ints."""
    def __init__(self,H):
        self.n=len(H)
        self.H=[[(Fraction(x[0]),Fraction(x[1])) for x in row] for row in H]
        for i in range(self.n):
            for j in range(self.n):
                assert self.H[i][j]==wconj(self.H[j][i]), (i,j,self.H[i][j],wconj(self.H[j][i]))
        D=det_g(self.H,wmul,wadd,wsub,wzero)
        assert D[1]==0
        self.Dint=int(D[0]); self.k=vp_int(self.Dint,2)
        self.Dodd=self.Dint//(2**self.k)
        self.mod=2**self.k
        self.adj=adj_g(self.H,wmul,wadd,wsub,wzero,lambda z:(-z[0],-z[1]))
    def preimages(self):
        m=self.mod
        if self.k==0:
            return {tuple((0,0) for _ in range(self.n)): tuple((0,0) for _ in range(self.n))}
        R=[(a,b) for a in range(m) for b in range(m)]
        pre={}
        for z in product(R, repeat=self.n):
            out=[]
            for i in range(self.n):
                s0=0; s1=0
                for j in range(self.n):
                    Aij=self.adj[i][j]; zj=z[j]
                    # multiply (A0,A1)*(z0,z1) using wmul integer formula
                    a,b=int(Aij[0]),int(Aij[1]); c,d=zj
                    s0 += a*c-b*d
                    s1 += a*d+b*c-b*d
                out.append((s0%m,s1%m))
            out=tuple(out)
            if out not in pre: pre[out]=z
        return pre
    def q_dict(self):
        pre=self.preimages(); m=self.mod
        out={}
        for a,z in pre.items():
            if self.k==0:
                out[a]=Fraction(0); continue
            s=wzero()
            for i in range(self.n):
                for j in range(self.n):
                    zi=(Fraction(z[i][0]),Fraction(z[i][1]))
                    zj=(Fraction(z[j][0]),Fraction(z[j][1]))
                    s=wadd(s,wmul(wmul(wconj(zi),self.adj[i][j]),zj))
            # s should be rational
            assert s[1]==0, s
            val=Fraction(self.Dodd)*s[0]/m
            out[a]=mod1(val)
        return out

if __name__=="__main__":
    print("=== Z_3[i], H=(3): anisotropic (Z/3)^2 form ===")
    L=HermLatticePi([[(3,0)]],3); print(L.report())
    print("=== Z_3[i], H=(1): unimodular ===")
    print(HermLatticePi([[(1,0)]],3).report())
    print("=== Z_3[i], H=(9) ===")
    print(HermLatticePi([[(9,0)]],3).report())
    print("=== Z_3[i], H=[[1,2],[2,2]] (det=-2 unit mod 3) ===")
    print(HermLatticePi([[(1,0),(2,0)],[(2,0),(2,0)]],3).report())
    print("=== Z_3[i], H=[[3,1],[1,3]] det=8 mod3=2 unit ===")
    print(HermLatticePi([[(3,0),(1,0)],[(1,0),(3,0)]],3).report())

    print("\n=== unramified Z_2[w], H=(2): disc form F_1 ===")
    L=HermUnram([[(2,0)]]); print(L.k, L.Dint, L.q_dict())
    print("=== unramified, H=(1): unimodular ===")
    L=HermUnram([[(1,0)]]); print(L.k, L.Dint, L.q_dict())
    print("=== unramified, H=(4) ===")
    L=HermUnram([[(4,0)]]); print(L.k, L.Dint, L.q_dict())
    print("=== unramified, H=[[1,2],[2,2]] det -2 ===")
    L=HermUnram([[(1,0),(2,0)],[(2,0),(2,0)]]); print(L.k,L.Dint,L.q_dict())
