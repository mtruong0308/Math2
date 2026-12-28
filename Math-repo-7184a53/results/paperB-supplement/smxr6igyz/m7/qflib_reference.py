"""Exact finite metric groups (A,q), q:A->Q/Z, nondegenerate polar form.

Representation: A = prod_i Z/n_i (mods), x=(x_i),
  q(x) = sum_i a_i x_i^2 / n_i^2 + sum_{i<j} c_ij x_i x_j / gcd(n_i,n_j)  (mod 1)
with n_i | 2 a_i.  Every quadratic form with nondegenerate polar form is
isometric (over Z) to one in this parametrisation; all our enumerated forms come
with an explicit orthogonal block decomposition in Wall-Durfee / diagonal form.
"""
from fractions import Fraction
from math import gcd
from collections import deque
import itertools, json, os

# ---------------------------------------------------------------- basic MG
class MG:
    __slots__ = ('mods','a','c','blocks')
    def __init__(self, mods, a, c=None, blocks=None):
        mods = tuple(int(m) for m in mods)
        # sort mods nondecreasing together with a,c (canonical order)
        order = sorted(range(len(mods)), key=lambda i: mods[i])
        self.mods = tuple(mods[i] for i in order)
        self.a = tuple(int(a[i]) % (self.mods[k]**2) for k,i in enumerate(order))
        self.c = {}
        if c:
            pos = {old:new for new,old in enumerate(order)}
            for (i,j),v in c.items():
                ii,jj = pos[i],pos[j]
                if ii>jj: ii,jj=jj,ii
                g = gcd(self.mods[ii], self.mods[jj])
                v = int(v) % g
                if v: self.c[(ii,jj)] = v
        for i,n in enumerate(self.mods):
            assert (2*self.a[i]) % n == 0, ("n|2a", self.mods, self.a, i)
        self.blocks = tuple(blocks) if blocks is not None else None
    @staticmethod
    def from_blocks(blocks):
        mods=[]; a=[]; c={}; offset=0
        for bl in blocks:
            if bl[0]=='C':
                _,r,t = bl; n=2**r; mods.append(n); a.append((t*2**(r-1))%(n*n)); offset+=1
            elif bl[0]=='U':
                _,p,k,u = bl; n=p**k; mods.append(n); a.append((u*n)%(n*n)); offset+=1
            elif bl[0]=='E':
                _,r = bl; m=2**r; mods += [m,m]; a += [0,0]; c[(offset,offset+1)]=1; offset+=2
            elif bl[0]=='F':
                _,r = bl; m=2**r; mods += [m,m]; a += [m,m]; c[(offset,offset+1)]=1; offset+=2
            else:
                raise ValueError(bl)
        g = MG(tuple(mods), tuple(a), c, blocks=tuple(blocks))
        return g
    def size(self):
        s=1
        for m in self.mods: s*=m
        return s
    def elem(self):
        return itertools.product(*[range(m) for m in self.mods])
    def r(self): return len(self.mods)
    def q(self, x):
        v=Fraction(0)
        for i,n in enumerate(self.mods):
            xi=x[i]%n
            if xi: v += Fraction(self.a[i]*xi*xi, n*n)
        for (i,j),cc in self.c.items():
            g=gcd(self.mods[i],self.mods[j])
            v += Fraction(cc*(x[i]%self.mods[i])*(x[j]%self.mods[j]), g)
        return v % 1
    def b(self, x, y):
        v=Fraction(0)
        for i,n in enumerate(self.mods):
            xi=x[i]%n; yi=y[i]%n
            if xi and yi: v += Fraction(2*self.a[i]*xi*yi, n*n)
        for (i,j),cc in self.c.items():
            g=gcd(self.mods[i],self.mods[j])
            xi=x[i]%self.mods[i]; xj=x[j]%self.mods[j]
            yi=y[i]%self.mods[i]; yj=y[j]%self.mods[j]
            v += Fraction(cc*(xi*yj + xj*yi), g)
        return v % 1
    def is_nondegenerate(self):
        if not self.mods: return True
        for x in self.elem():
            if not any(x): continue
            if all(self.b(x, tuple(1 if k==j else 0 for k in range(self.r())) )==0 for j in range(self.r())):
                return False
        return True
    def value_dist(self):
        d={}
        for x in self.elem():
            v=self.q(x); d[v]=d.get(v,0)+1
        return d
    def order_value_dist(self):
        from math import lcm
        d={}
        for x in self.elem():
            o=1
            for xi,n in zip(x,self.mods):
                o=lcm(o, n//gcd(n,xi))
            key=(o, self.q(x)); d[key]=d.get(key,0)+1
        return tuple(sorted(d.items()))
    def neg(self):
        a2=tuple((-x)%(n*n) for x,n in zip(self.a,self.mods))
        c2={}
        for (i,j),cc in self.c.items():
            g=gcd(self.mods[i],self.mods[j]); c2[(i,j)]=(-cc)%g
        return MG(self.mods,a2,c2,blocks=tuple(neg_block(b) for b in self.blocks) if self.blocks else None)
    def __repr__(self):
        return "MG(%s,%s,%s)"%(self.mods,self.a,self.c)

def neg_block(bl):
    if bl[0]=='C': return ('C',bl[1], (-bl[2])%8 if bl[1]>=2 else (-bl[2])%4)
    if bl[0]=='U': return ('U',bl[1],bl[2],(-bl[3])%bl[1])
    return bl  # E,F are self-negative

def direct_sum(g,h):
    blocks = None
    if g.blocks is not None and h.blocks is not None:
        blocks = g.blocks + h.blocks
    mods = g.mods + h.mods
    r=len(g.mods)
    a = g.a + h.a
    c = dict(g.c)
    for (i,j),v in h.c.items(): c[(i+r,j+r)] = v
    return MG(mods,a,c,blocks=blocks)

def direct_sum_list(lst):
    res = MG((),(),None,blocks=())
    for g in lst: res = direct_sum(res,g)
    return res

# ---------------------------------------------------------------- isometry
def _hom_candidates(g, i):
    ni = g.mods[i]
    ranges=[]
    for n in g.mods:
        step = n // gcd(n,ni)
        ranges.append(range(0,n,step))
    return list(itertools.product(*ranges))

def isometry_search(g1,g2):
    """Exact search for an isometry g1 -> g2 (same group structure)."""
    if g1.mods != g2.mods: return None
    if g1.value_dist() != g2.value_dist(): return None
    if g1.order_value_dist() != g2.order_value_dist(): return None
    r=g1.r()
    if r==0: return ()
    basis = [tuple(1 if k==i else 0 for k in range(r)) for i in range(r)]
    cand=[]
    for i in range(r):
        tq = g1.q(basis[i])
        lst=[x for x in _hom_candidates(g1,i) if g2.q(x)==tq]
        if not lst: return None
        cand.append(lst)
    b1={(i,j): g1.b(basis[i],basis[j]) for i in range(r) for j in range(i+1,r)}
    chosen=[]
    def generates(chosen):
        # size of subgroup generated by chosen
        zero=tuple(0 for _ in range(r))
        seen={zero}; dq=deque([zero])
        while dq:
            u=dq.popleft()
            for h in chosen:
                v=tuple((u[k]+h[k])%g1.mods[k] for k in range(r))
                if v not in seen:
                    seen.add(v); dq.append(v)
        return len(seen)==g1.size()
    def rec(i):
        if i==r:
            if not generates(chosen): return None
            ch=tuple(chosen)
            for x in g1.elem():
                sx=tuple(sum(x[t]*ch[t][k] for t in range(r))%g1.mods[k] for k in range(r))
                if g2.q(sx)!=g1.q(x): return None
            return ch
        for x in cand[i]:
            ok=True
            for j in range(i):
                if g2.b(x,chosen[j]) != b1[(j,i)]:
                    ok=False; break
            if not ok: continue
            chosen.append(x)
            ans=rec(i+1)
            if ans is not None: return ans
            chosen.pop()
        return None
    return rec(0)

# ---------------------------------------------------------------- blocks and c
def legendre(a,p):
    a%=p
    if a==0: return 0
    r=pow(a,(p-1)//2,p)
    return 1 if r==1 else -1

def eps_t(t):
    t%=8
    return 0 if t in (1,7) else 1

def block_c(bl):
    if bl[0]=='C':
        _,r,t = bl
        return (t + 4*r*eps_t(t)) % 8
    if bl[0]=='E': return 0
    if bl[0]=='F': return (4*bl[1]) % 8
    if bl[0]=='U':
        _,p,k,u = bl
        if k%2==0: return 0
        leg = legendre(u%p,p)
        if p%4==3:
            return (2*leg) % 8
        else:
            return 0 if leg==1 else 4
    raise ValueError(bl)

def blocks_c(blocks):
    return sum(block_c(b) for b in blocks) % 8

def block_order(bl):
    if bl[0]=='C': return 2**bl[1]
    if bl[0]=='E' or bl[0]=='F': return 2**(2*bl[1])
    if bl[0]=='U': return bl[1]**bl[2]
    raise ValueError(bl)

def blocks_order(blocks):
    s=1
    for b in blocks: s*=block_order(b)
    return s

def block_length_contrib(bl):
    if bl[0]=='C': return {2:1}
    if bl[0] in ('E','F'): return {2:2}
    if bl[0]=='U': return {bl[1]:1}
    raise ValueError(bl)

def blocks_lengths(blocks):
    d={}
    for b in blocks:
        for p,e in block_length_contrib(b).items(): d[p]=d.get(p,0)+e
    return d

def has_C1(blocks):
    return any(b[0]=='C' and b[1]==1 for b in blocks)

def U2_of_blocks(blocks):
    """unit class mod 8 of det K_2(q) for a 2-primary form with no C_1 block"""
    u=1
    for b in blocks:
        if b[0]=='C':
            assert b[1]>=2
            u = (u * (b[2]%8)) % 8
        elif b[0]=='E': u=(u*7)%8
        elif b[0]=='F': u=(u*3)%8
        elif b[0]=='U':
            continue
        else: raise ValueError("bad block")
    return u

def odd_unit_prod(blocks,p):
    """product of 2u mod p over odd p-blocks (Legendre class of det K_p)."""
    prod=1
    for b in blocks:
        if b[0]=='U' and b[1]==p:
            prod = (prod * (2*(b[3]%p))) % p
    return prod

# ---------------------------------------------------------------- Nikulin boundary
def odd_parts_of_N(N):
    d={}
    n=N; p=2
    while p*p<=n:
        if n%p==0:
            e=0
            while n%p==0: n//=p; e+=1
            d[p]=e
        p += 1 if p==2 else 2
    if n>1: d[n]=d.get(n,0)+1
    return d

def boundary_conditions(blocks, sign=1):
    """Return (ok_B, ok_C, details). sign = +-1 is (-1)^{t_-} in Nikulin B."""
    N = blocks_order(blocks)
    lens = blocks_lengths(blocks)
    ell = max(lens.values()) if lens else 0
    # odd B conditions: only p with ell_p == ell
    okB=True; details=[]
    for p,ellp in sorted(lens.items()):
        if p==2 or ellp!=ell: continue
        Np = N
        while Np % p == 0: Np//=p
        lhs = legendre(Np % p, p)
        rhs_unit = odd_unit_prod(blocks,p)
        rhs = legendre((sign * rhs_unit) % p, p)
        ok = (lhs==rhs)
        details.append(('B',p,ell,lhs,rhs,ok))
        if not ok: okB=False
    # 2-adic C condition
    okC=True
    if lens.get(2,0)==ell and ell>0 and not has_C1(blocks):
        Nodd=N
        while Nodd%2==0: Nodd//=2
        U=U2_of_blocks(blocks)
        ok = (Nodd % 8 == U % 8) or (Nodd % 8 == (-U) % 8)
        details.append(('C2',2,ell,Nodd%8,U,ok))
        if not ok: okC=False
    return (okB and okC), details

def s_min_from_blocks(blocks):
    N=blocks_order(blocks)
    if N==1: return 0
    c=blocks_c(blocks)
    lens=blocks_lengths(blocks)
    ell=max(lens.values()) if lens else 0
    delta=(c-ell)%8
    if delta!=0:
        return ell+delta
    # ell ≡ c mod 8
    ok,_=boundary_conditions(blocks, sign=1)
    return ell if ok else ell+8

def r0(c):
    c%=8
    return 2+min(c,8-c)

def s_indef_from_blocks(blocks):
    N=blocks_order(blocks)
    c=blocks_c(blocks)
    lens=blocks_lengths(blocks)
    ell=max(lens.values()) if lens else 0
    if N==1:
        return 2
    r0c=r0(c)
    if ell<=r0c:
        rbase=r0c
    else:
        rbase=ell if (ell-c)%2==0 else ell+1
    if rbase>ell:
        return rbase
    # rbase == ell; need parity ell==c mod2 (true)
    sign = 1 if ((ell-c)//2)%2==0 else -1
    ok,_=boundary_conditions(blocks, sign=sign)
    return ell if ok else ell+2

def signature_exists(blocks, tp, tm):
    """Nikulin criterion: existence of even lattice of signature (tp,tm) with this disc form."""
    N=blocks_order(blocks)
    r=tp+tm; sig=(tp-tm)%8
    c=blocks_c(blocks)
    if N==1:
        # trivial form: even unimodular lattice of signature (tp,tm) exists iff 8|(tp-tm), tp+tm>0
        return (r>0 and (tp-tm)%8==0)
    if sig != c: return False
    lens=blocks_lengths(blocks); ell=max(lens.values()) if lens else 0
    if r<ell: return False
    if r>ell: return True
    sign = 1 if tm%2==0 else -1
    ok,_=boundary_conditions(blocks, sign=sign)
    return ok

def invariants_from_blocks(blocks):
    N=blocks_order(blocks)
    c=blocks_c(blocks)
    lens=blocks_lengths(blocks)
    ell=max(lens.values()) if lens else 0
    okp,detp = boundary_conditions(blocks, sign=1)
    # indefinite boundary at rank ell if parity allows
    if (ell-c)%2==0:
        sign = 1 if ((ell-c)//2)%2==0 else -1
        oki,dti = boundary_conditions(blocks, sign=sign)
    else:
        sign=None; oki=False; dti=[]
    return {
      'order': N, 'c': c, 'lengths': lens, 'ell': ell,
      'even2': (not has_C1(blocks)) if lens.get(2,0)>0 else True,
      'eps_def': okp, 'eps_indef_rank_ell': oki, 'indef_sign': sign,
      's_min': s_min_from_blocks(blocks), 's_indef': s_indef_from_blocks(blocks),
      'boundary_details_def': detp, 'boundary_details_indef': dti,
    }

# ---------------------------------------------------------------- numerical Gauss sum
def c_numeric(g, dps=60):
    import mpmath as mp
    mp.mp.dps = dps
    S = mp.mpc(0)
    for x in g.elem():
        q = g.q(x)
        S += mp.e**(2j*mp.pi*mp.mpf(q.numerator)/q.denominator)
    tau = S / mp.sqrt(g.size())
    z8 = mp.e**(2j*mp.pi/8)
    best=None; bestc=None
    for cc in range(8):
        d=abs(tau - z8**cc)
        if best is None or d<best: best=d; bestc=cc
    return bestc, best

# ---------------------------------------------------------------- enumeration
def partitions(n, maxpart=None):
    if n==0:
        yield ()
        return
    if maxpart is None or maxpart>n: maxpart=n
    for p in range(maxpart,0,-1):
        for rest in partitions(n-p,p):
            yield (p,)+rest

def abelian_types_primary(p,e):
    """elementary-divisor tuples for abelian p-groups of order p^e"""
    for part in partitions(e):
        yield tuple(sorted(p**a for a in part))

def blocks_options_2(e):
    opts=[]
    for r in range(1,e+1):
        ts=(1,3) if r==1 else (1,3,5,7)
        for t in ts: opts.append((('C',r,t), r))
    for r in range(1,e//2+1):
        opts.append((('E',r), 2*r))
        opts.append((('F',r), 2*r))
    return opts

def gen_block_multisets(e, opts):
    res=[]
    def rec(start, rem, cur):
        if rem==0:
            res.append(tuple(cur)); return
        for idx in range(start,len(opts)):
            bl,w=opts[idx]
            if w>rem: continue
            rec(idx, rem-w, cur+[bl])
    rec(0,e,[])
    return res

def _dedupe(forms):
    """forms: list of (MG, blocktuple or None); dedupe by exact isometry."""
    buckets={}
    reps=[]; rep_blocks=[]
    for g, blocks in forms:
        key=(g.mods, g.order_value_dist())
        found=None
        for idx in buckets.get(key,[]):
            if isometry_search(g, reps[idx]) is not None:
                found=idx; break
        if found is None:
            idx=len(reps); reps.append(g); rep_blocks.append([blocks] if blocks is not None else [])
            buckets.setdefault(key,[]).append(idx)
        else:
            if blocks is not None: rep_blocks[found].append(blocks)
    return reps, rep_blocks

_cache={}
def enumerate_2power(e):
    if e in _cache: return _cache[e]
    forms=[]
    for ms in gen_block_multisets(e, blocks_options_2(e)):
        g=MG.from_blocks(list(ms))
        assert g.is_nondegenerate(), ms
        forms.append((g, ms))
    reps, rblocks = _dedupe(forms)
    _cache[e]=(reps,rblocks)
    return reps,rblocks

def enumerate_odd(p,e):
    key=('odd',p,e)
    if key in _cache: return _cache[key]
    forms=[]
    for mods in abelian_types_primary(p,e):
        unit_ranges=[]
        for n in mods:
            unit_ranges.append([u for u in range(1,n) if gcd(u,n)==1])
        for us in itertools.product(*unit_ranges):
            a=tuple(u*n for u,n in zip(us,mods))
            g=MG(mods,a,None,blocks=tuple(('U',p,int(round(__import__('math').log(n,p))),u%p) for u,n in zip(us,mods)))
            if g.is_nondegenerate():
                forms.append((g,g.blocks))
    reps,rblocks=_dedupe(forms)
    _cache[key]=(reps,rblocks)
    return reps,rblocks

def primary_classes(p,e):
    if e==0: return [MG((),(),None,blocks=())]
    if p==2:
        reps,_=enumerate_2power(e); return reps
    reps,_=enumerate_odd(p,e); return reps

def all_classes(N):
    fac=odd_parts_of_N(N)
    primes=sorted(fac)
    lists=[primary_classes(p,fac[p]) for p in primes]
    out=[]
    for combo in itertools.product(*lists):
        out.append(direct_sum_list(list(combo)))
    return out

if __name__=='__main__':
    # quick sanity
    for N in range(1,13):
        cls=all_classes(N)
        print(N,len(cls))
