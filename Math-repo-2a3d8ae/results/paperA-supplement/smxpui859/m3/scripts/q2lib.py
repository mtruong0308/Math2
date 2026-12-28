"""Exact finite quadratic modules, isometry search, and higher Gauss phases.

Conventions as in reality.tex def:metric:
  A = prod_i Z/n_i, q(x) = sum_i a_i x_i^2/n_i^2 + sum_{i<j} c_ij x_i x_j/gcd(n_i,n_j),
  n_i | 2 a_i,  b(x,y)=q(x+y)-q(x)-q(y) nondegenerate.
Blocks: C_r(t)=(Z/2^r, t x^2/2^{r+1}), E_r=((Z/2^r)^2, xy/2^r),
        F_r=((Z/2^r)^2, (x^2+xy+y^2)/2^r), O(p,k,u)=(Z/p^k, u x^2/p^k).

All arithmetic is exact (Fractions and Q(zeta_N) reduced modulo Phi_N).
"""
from fractions import Fraction
from math import gcd, lcm, isqrt
from functools import reduce
import itertools
from collections import deque

# ---------------- cyclotomic arithmetic ----------------
_phi_cache = {}
def cyclotomic_coeffs(N):
    if N not in _phi_cache:
        import sympy as sp
        x = sp.Symbol('x')
        p = sp.Poly(sp.cyclotomic_poly(N, x), x)
        _phi_cache[N] = [int(c) for c in p.all_coeffs()][::-1]  # low to high, monic
    return _phi_cache[N]

class Cyc:
    __slots__ = ('N','c','phi')
    def __init__(self, N, coeffs=None):
        self.N = int(N)
        Phi = cyclotomic_coeffs(self.N)
        d = len(Phi)-1
        self.phi = d
        if coeffs is None:
            self.c = tuple(Fraction(0) for _ in range(d)); return
        a = [Fraction(x) for x in coeffs]
        if len(a) < d: a += [Fraction(0)]*(d-len(a))
        for k in range(len(a)-1, d-1, -1):
            ck = a[k]
            if ck:
                a[k] = Fraction(0)
                for j in range(d):
                    if Phi[j]:
                        a[k-d+j] -= ck*Phi[j]
        self.c = tuple(a[:d])
    @staticmethod
    def zero(N): return Cyc(N)
    @staticmethod
    def one(N): return Cyc(N,[Fraction(1)])
    @staticmethod
    def zeta(N,k): return Cyc(N,[Fraction(0)]*int(k%N)+[Fraction(1)])
    def __add__(self,o):
        if isinstance(o,int): o=Cyc(self.N,[Fraction(o)])
        assert self.N==o.N
        return Cyc(self.N,[a+b for a,b in zip(self.c,o.c)])
    __radd__=__add__
    def __neg__(self): return Cyc(self.N,[-a for a in self.c])
    def __sub__(self,o): return self+(-o)
    def __mul__(self,o):
        if isinstance(o,int): return Cyc(self.N,[a*o for a in self.c])
        assert self.N==o.N
        d=self.phi
        conv=[Fraction(0)]*(2*d-1)
        for i,ai in enumerate(self.c):
            if ai:
                for j,bj in enumerate(o.c):
                    if bj: conv[i+j]+=ai*bj
        return Cyc(self.N,conv)
    __rmul__=__mul__
    def __eq__(self,o):
        if isinstance(o,int): o=Cyc(self.N,[Fraction(o)])
        return self.N==o.N and self.c==o.c
    def __hash__(self): return hash((self.N,self.c))
    def __repr__(self):
        nz=[(k,v) for k,v in enumerate(self.c) if v]
        return "Cyc(%d,%s)"%(self.N,nz)

def cyc_conj(x):
    N=x.N
    coeffs=[Fraction(0)]*N
    for k,v in enumerate(x.c):
        if v: coeffs[(-k)%N]+=v
    return Cyc(N,coeffs)

def cyc_is_zero(x): return all(v==0 for v in x.c)

def _kronecker(D,a):
    from sympy import kronecker_symbol
    return int(kronecker_symbol(D,a))

def sqrt_int_in_cyc(n,N):
    """Return sqrt(n) in Q(zeta_N), assuming conductor divides N; exact."""
    r=isqrt(n)
    if r*r==n: return Cyc(N,[Fraction(r)])
    # factor n
    mm=n; fac={}; p=2
    while p*p<=mm:
        while mm%p==0:
            fac[p]=fac.get(p,0)+1; mm//=p
        p += 1 if p==2 else 2
    if mm>1: fac[mm]=fac.get(mm,0)+1
    d=1; f=1
    for p,e in fac.items():
        f *= p**(e//2)
        if e%2: d*=p
    D = d if d%4==1 else 4*d
    if N % abs(D) != 0:
        raise ValueError("Q(zeta_%d) does not contain sqrt(%d) (need |D|=%d)"%(N,n,abs(D)))
    coeffs=[Fraction(0)]*N
    for a in range(1,abs(D)):
        kr=_kronecker(D,a)
        if kr: coeffs[(a*(N//abs(D)))%N]+=kr
    sqD=Cyc(N,coeffs)
    sqd = sqD if d%4==1 else Cyc(N,[x/2 for x in sqD.c])
    return sqd*f

def fundamental_disc_of_squarefree(n):
    """For squarefree part d of n, return |fundamental discriminant of Q(sqrt d)|."""
    # factor squarefree part
    mm=n; d=1; p=2
    while p*p<=mm:
        e=0
        while mm%p==0:
            mm//=p; e+=1
        if e%2: d*=p
        p += 1 if p==2 else 2
    if mm>1: d*=mm
    D = d if d%4==1 else 4*d
    return abs(D), d

def gauss_phase(qvals, n=1):
    """qvals: list of Fractions q(a) for all a in A.
    Returns (sigma, M) where tau_n(q)=sum_a exp(2pi i n q(a)) is zero -> sigma=None,
    otherwise sigma in Z/8 and M=|tau|^2>0 is a positive integer:
        tau_n(q) = sqrt(M) * zeta_8^sigma .
    Exact: equality checked in Q(zeta_N), N=lcm(8, denominators, conductor sqrt(M)).
    """
    vv=[(Fraction(v)*n)%1 for v in qvals]
    N0=8
    for v in vv: N0=lcm(N0,v.denominator)
    # sum in Q(zeta_N0)
    cnt={}
    for v in vv:
        e=(v.numerator*(N0//v.denominator))%N0
        cnt[e]=cnt.get(e,0)+1
    S=Cyc(N0)
    for e,m in cnt.items():
        S = S + Cyc.zeta(N0,e)*m
    if cyc_is_zero(S):
        return None, 0
    # |S|^2 should be a positive integer
    M_cyc = S * cyc_conj(S)
    # convert rational
    if not all(x.denominator==1 for x in M_cyc.c):
        raise RuntimeError("|tau|^2 not integral: %r"%M_cyc)
    M=int(M_cyc.c[0])
    if M<=0:
        raise RuntimeError("bad |tau|^2 %d"%M)
    # choose N containing N0, zeta_8, sqrt(M)
    Dsq,_=fundamental_disc_of_squarefree(M)
    N=lcm(N0,Dsq,8)
    # embed S: zeta_N0 = zeta_N^{N//N0}
    coeffs=[Fraction(0)]*N
    for k,v in enumerate(S.c):
        if v:
            coeffs[(k*(N//N0))%N]+=v
    Sbig=Cyc(N,coeffs)
    sq=sqrt_int_in_cyc(M,N)
    z8=Cyc.zeta(N,N//8)
    zc=Cyc.one(N)
    hits=[]
    for c in range(8):
        if Sbig == sq*zc:
            hits.append(c)
        zc = zc*z8
    if len(hits)!=1:
        raise RuntimeError("phase determination failed: %s"%hits)
    return hits[0], M

# ---------------- finite quadratic modules ----------------
class MG:
    def __init__(self, mods, a, c=None):
        self.mods=tuple(int(m) for m in mods)
        self.r=len(self.mods)
        self.a=tuple(int(x)%(self.mods[i]**2) for i,x in enumerate(a))
        self.c={}
        if c:
            for (i,j),v in c.items():
                i,j=(i,j) if i<j else (j,i)
                g=gcd(self.mods[i],self.mods[j])
                self.c[(i,j)]=int(v)%g
        for i,n in enumerate(self.mods):
            assert (2*self.a[i])%n==0
    @staticmethod
    def from_blocks(blocks):
        mods=[]; a=[]; c={}; off=0
        for bl in blocks:
            if bl[0]=='C':
                _,r,t=bl; n=2**r; mods.append(n); a.append(t*2**(r-1)); off+=1
            elif bl[0]=='U':
                _,p,k,u=bl; n=p**k; mods.append(n); a.append(u*n); off+=1
            elif bl[0]=='Z':
                _,n,num,den=bl; mods.append(n); av=Fraction(num*n*n,den)
                assert av.denominator==1; a.append(int(av)); off+=1
            elif bl[0]=='E':
                _,r=bl; m=2**r; mods += [m,m]; a += [0,0]; c[(off,off+1)]=1; off+=2
            elif bl[0]=='F':
                _,r=bl; m=2**r; mods += [m,m]; a += [m,m]; c[(off,off+1)]=1; off+=2
            else: raise ValueError(bl)
        return MG(tuple(mods),tuple(a),c)
    def size(self):
        s=1
        for m in self.mods: s*=m
        return s
    def elem(self):
        return itertools.product(*[range(m) for m in self.mods])
    def q(self,x):
        v=Fraction(0)
        for i,n in enumerate(self.mods):
            if x[i]: v += Fraction(self.a[i]*x[i]*x[i], n*n)
        for (i,j),cc in self.c.items():
            if x[i] and x[j]:
                g=gcd(self.mods[i],self.mods[j]); v += Fraction(cc*x[i]*x[j],g)
        return v%1
    def b(self,x,y):
        v=Fraction(0)
        for i,n in enumerate(self.mods):
            if x[i] and y[i]: v += Fraction(2*self.a[i]*x[i]*y[i], n*n)
        for (i,j),cc in self.c.items():
            g=gcd(self.mods[i],self.mods[j])
            if x[i] and y[j]: v += Fraction(cc*x[i]*y[j],g)
            if x[j] and y[i]: v += Fraction(cc*x[j]*y[i],g)
        return v%1
    def qvals_list(self):
        return [self.q(x) for x in self.elem()]
    def value_dist(self):
        d={}
        for x in self.elem():
            v=self.q(x); d[v]=d.get(v,0)+1
        return d
    def is_nondegenerate(self):
        for x in self.elem():
            if not any(x): continue
            if all(self.b(x, tuple(1 if k==j else 0 for k in range(self.r)))==0 for j in range(self.r)):
                return False
        return True
    def negative(self):
        a2=tuple((-x)%(n*n) for x,n in zip(self.a,self.mods))
        c2={}
        for (i,j),cc in self.c.items():
            g=gcd(self.mods[i],self.mods[j]); c2[(i,j)]=(-cc)%g
        return MG(self.mods,a2,c2)
    def orthogonal(self,o):
        mods=self.mods+o.mods; r=self.r
        a=self.a+o.a; c=dict(self.c)
        for (i,j),v in o.c.items(): c[(i+r,j+r)]=v
        return MG(mods,a,c)

def direct_sum(lst):
    res=MG((),())
    for g in lst: res=res.orthogonal(g)
    return res

# ---------------- isometries / automorphisms ----------------
def _hom_candidates(mg,i):
    ni=mg.mods[i]
    ranges=[]
    for n in mg.mods:
        step=n//gcd(n,ni); ranges.append(range(0,n,step))
    return list(itertools.product(*ranges))

def isometry_search(g1,g2):
    assert g1.mods==g2.mods
    r=g1.r
    if g1.value_dist()!=g2.value_dist(): return None
    cand=[]
    for i in range(r):
        ni=g1.mods[i]; ei=tuple(1 if k==i else 0 for k in range(r)); tq=g1.q(ei)
        lst=[x for x in _hom_candidates(g1,i) if g2.q(x)==tq]
        cand.append(lst)
    b1={}
    for i in range(r):
        ei=tuple(1 if k==i else 0 for k in range(r))
        for j in range(i+1,r):
            ej=tuple(1 if k==j else 0 for k in range(r)); b1[(i,j)]=g1.b(ei,ej)
    def generates(chosen):
        S={tuple(0 for _ in range(r))}; dq=deque([tuple(0 for _ in range(r))])
        while dq:
            u=dq.popleft()
            for g in chosen:
                v=tuple((u[k]+g[k])%g1.mods[k] for k in range(r))
                if v not in S: S.add(v); dq.append(v)
        return len(S)==g1.size()
    chosen=[]
    def rec(i):
        if i==r:
            if generates(chosen):
                ch=tuple(chosen)
                for x in g1.elem():
                    sx=tuple(sum(x[t]*ch[t][k] for t in range(r))%g1.mods[k] for k in range(r))
                    if g2.q(sx)!=g1.q(x): return None
                return ch
            return None
        for x in cand[i]:
            ok=True
            for j in range(i):
                if g2.b(x,chosen[j])!=b1[(j,i)]: ok=False; break
            if not ok: continue
            chosen.append(x); ans=rec(i+1)
            if ans is not None: return ans
            chosen.pop()
        return None
    return rec(0)

def find_anti_isometry(g, want_involution=False):
    r=g.r
    if g.size()==1: return tuple()
    cand=[]
    for i in range(r):
        ei=tuple(1 if k==i else 0 for k in range(r)); tq=(-g.q(ei))%1
        cand.append([x for x in _hom_candidates(g,i) if g.q(x)==tq])
    b1={}
    for i in range(r):
        ei=tuple(1 if k==i else 0 for k in range(r))
        for j in range(i+1,r):
            ej=tuple(1 if k==j else 0 for k in range(r)); b1[(i,j)]=(-g.b(ei,ej))%1
    def generates(chosen):
        S={tuple(0 for _ in range(r))}; dq=deque([tuple(0 for _ in range(r))])
        while dq:
            u=dq.popleft()
            for h in chosen:
                v=tuple((u[k]+h[k])%g.mods[k] for k in range(r))
                if v not in S: S.add(v); dq.append(v)
        return len(S)==g.size()
    def apply_sigma(sig,x):
        return tuple(sum(x[t]*sig[t][k] for t in range(r))%g.mods[k] for k in range(r))
    chosen=[]
    def rec(i):
        if i==r:
            if not generates(chosen): return None
            sig=tuple(chosen)
            for x in g.elem():
                if g.q(apply_sigma(sig,x)) != (-g.q(x))%1: return None
            if want_involution:
                for j in range(r):
                    ej=tuple(1 if k==j else 0 for k in range(r))
                    if apply_sigma(sig,apply_sigma(sig,ej))!=ej: return None
            return sig
        for x in cand[i]:
            ok=True
            for j in range(i):
                if g.b(x,chosen[j])!=b1[(j,i)]: ok=False; break
            if not ok: continue
            chosen.append(x); ans=rec(i+1)
            if ans is not None: return ans
            chosen.pop()
        return None
    return rec(0)

# ---------------- enumeration of 2-primary forms ----------------
def partitions(n,maxpart=None):
    if maxpart is None or maxpart>n: maxpart=n
    if n==0:
        yield []; return
    for p in range(maxpart,0,-1):
        for rest in partitions(n-p,p): yield [p]+rest

def abtypes2(e):
    return [tuple(sorted(2**a for a in part)) for part in partitions(e)]

_elem2_cache={}
def _orth_bases(n):
    vecs=[v for v in itertools.product([0,1],repeat=n) if sum(v)%2==1]
    res=[]
    def dot(v,w): return sum(a*b for a,b in zip(v,w))%2
    def rec(cols):
        if len(cols)==n: res.append(tuple(cols)); return
        for v in vecs:
            if all(dot(v,c)==0 for c in cols): rec(cols+[v])
    rec([]); return res

def elem2_reps(n):
    if n in _elem2_cache: return _elem2_cache[n]
    if n==0:
        res=[MG((),())]; _elem2_cache[n]=res; return res
    res=[]
    if n%2==0:
        m=n//2
        res.append(MG.from_blocks([('E',1)]*m))
        res.append(MG.from_blocks([('F',1)]+[('E',1)]*(m-1)))
    bases=_orth_bases(n)
    U=list(itertools.product([1,3],repeat=n))
    unseen=set(U); orbits=[]
    while unseen:
        u=next(iter(unseen)); orb=set()
        for M in bases:
            up=tuple(sum(M[i][j]*u[i] for i in range(n))%4 for j in range(n))
            orb.add(up)
        unseen-=orb; orbits.append(min(orb))
    for u in orbits:
        res.append(MG(tuple([2]*n),tuple(u),{}))
    _elem2_cache[n]=res
    return res

def forms_2group(mods):
    r=len(mods)
    a_ranges=[]
    for n in mods:
        a_ranges.append([a for a in range(n*n) if (2*a)%n==0])
    c_pairs=[(i,j,gcd(mods[i],mods[j])) for i in range(r) for j in range(i+1,r)]
    c_ranges=[range(g) for (_,_,g) in c_pairs]
    for avec in itertools.product(*a_ranges):
        for cvec in itertools.product(*c_ranges):
            c={}
            for (i,j,g),v in zip(c_pairs,cvec):
                if v: c[(i,j)]=v
            yield MG(mods,avec,c)

def enum_2group_by_type(mods):
    if all(m==2 for m in mods):
        return elem2_reps(len(mods))
    reps=[]; buckets={}
    for g in forms_2group(mods):
        if not g.is_nondegenerate(): continue
        vd=tuple(sorted(g.value_dist().items()))
        found=None
        for h in buckets.get(vd,[]):
            if isometry_search(g,h) is not None: found=h; break
        if found is None:
            reps.append(g); buckets.setdefault(vd,[]).append(g)
    return reps

def classes_2primary(exponent_max):
    """All isometry classes of 2-primary finite quadratic modules with total exponent <= e."""
    res=[]
    for e in range(0,exponent_max+1):
        for mods in abtypes2(e):
            for g in enum_2group_by_type(mods):
                res.append((e,mods,g))
    return res

# ---------------- block formulas (exact, proved) ----------------
def legendre(a,p):
    a%=p
    if a==0: return 0
    return 1 if pow(a,(p-1)//2,p)==1 else -1

def epsilon2(t):
    # (-1)^{eps(t)}=(2/t), t odd; eps=0 for t=1,7 mod8, 1 for 3,5 mod8
    t%=8
    if t in (1,7): return 0
    if t in (3,5): return 1
    raise ValueError(t)

def sigma_block(block, k):
    """Exact Kawauchi-Kojima / higher Gauss phase for a block at level k>=1.
    block tuple as in MG.from_blocks. Returns int 0..7 or None (infty)."""
    typ=block[0]
    if typ=='C':
        _,r,t=block
        if k==r: return None
        if k>r: return 0
        # k<r
        return (t + 4*(r-k)*epsilon2(t))%8
    if typ=='E':
        return 0
    if typ=='F':
        _,r=block
        if k>=r: return 0
        return 4 if ((r-k)%2) else 0
    if typ=='U':
        _,p,kexp,u=block
        # tau_{2^k}(O(p,kexp,u)); n=2^k
        if kexp%2==0:
            return 0
        n=2**k
        # G(un;p) phase: p=1 mod4 -> +1 (c=0); p=3 -> i (c=2)
        # tau_n = (u n / p) * (sqrt(p) if p=1 else i sqrt(p)) * p^{(kexp-1)/2}
        chi=legendre(u*n,p)
        if p%4==1:
            return 0 if chi==1 else 4
        else:
            return 2 if chi==1 else 6
    raise ValueError(block)

def sigma_blocks(blocks, k):
    """Product phase; None (infty) if any factor is None; sums mod8 otherwise."""
    s=0
    for b in blocks:
        v=sigma_block(b,k)
        if v is None: return None
        s=(s+v)%8
    return s

def max_exponent_blocks(blocks):
    r=0
    for b in blocks:
        if b[0]=='C': r=max(r,b[1])
        elif b[0] in ('E','F'): r=max(r,b[1])
        elif b[0]=='U': r=max(r,1)  # odd part never kills tau_{2^k} for k>=1
    return r

def sigma_sequence_MG(g, kmax=8):
    """Direct exact computation from the definition: k -> phase of tau_{2^k}(g), k=0..kmax.
    k=0 is c(g). Returns list with None for infty."""
    vals=g.qvals_list()
    out=[]
    for k in range(kmax+1):
        n=1<<k
        sig,M=gauss_phase(vals,n)
        out.append(sig)
    return out

def sigma_sequence_blocks(blocks, kmax=8):
    return [sigma_blocks(blocks,k) if k>=1 else sigma_blocks0(blocks) for k in range(kmax+1)]

def sigma_blocks0(blocks):
    # c(A,q) = sum block c values
    s=0
    for b in blocks:
        if b[0]=='C':
            _,r,t=b; s=(s+t+4*r*epsilon2(t))%8
        elif b[0]=='E': pass
        elif b[0]=='F':
            _,r=b; s=(s+4*r)%8
        elif b[0]=='U':
            _,p,k,u=b
            if k%2==0: pass
            else:
                if p%4==3: s=(s+2*legendre(u,p))%8
                else: s=(s+0 if legendre(u,p)==1 else s+4)%8
    return s%8
