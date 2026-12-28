import sys, itertools
sys.path.insert(0,'.')
from fractions import Fraction
from math import gcd, lcm
from metric import MG, direct_sum, isometry_search
from cyc import gauss_sum_c

# ---------- group types ----------
def partitions(n, maxpart=None):
    if maxpart is None or maxpart > n: maxpart = n
    if n == 0:
        yield []
        return
    for p in range(maxpart, 0, -1):
        for rest in partitions(n-p, p):
            yield [p]+rest

def abelian_types(N):
    """yield tuples of moduli (sorted) of all abelian groups of order N"""
    # factor N
    fac=[]
    n=N; p=2
    while p*p<=n:
        if n%p==0:
            e=0
            while n%p==0: n//=p; e+=1
            fac.append((p,e))
        p += 1 if p==2 else 2
    if n>1: fac.append((n,1))
    # for each prime, partitions of e give exponents
    choices=[]
    for p,e in fac:
        opts=[]
        for part in partitions(e):
            opts.append(tuple(p**a for a in part))
        choices.append(opts)
    for combo in itertools.product(*choices):
        mods=[]
        for c in combo: mods += list(c)
        yield tuple(sorted(mods))

# ---------- elementary 2-groups ----------
_elem_cache={}
def _orth_bases(n):
    vecs=[v for v in itertools.product([0,1], repeat=n) if sum(v)%2==1]
    res=[]
    def dot(v,w): return sum(a*b for a,b in zip(v,w))%2
    def rec(cols):
        if len(cols)==n:
            res.append(tuple(cols)); return
        for v in vecs:
            if all(dot(v,c)==0 for c in cols):
                rec(cols+[v])
    rec([])
    return res

_elem_cache={}
def elem2_reps(n):
    """representatives of metric groups on (Z/2)^n (thm:elem2)"""
    if n in _elem_cache: return _elem_cache[n]
    if n==0:
        res=[MG((),())]
        _elem_cache[n]=res; return res
    res=[]
    # alternating: n even (Arf 0 and 1)
    if n%2==0:
        m=n//2
        res.append(MG.from_blocks([('E',1)]*m))
        res.append(MG.from_blocks([('F',1)]+[('E',1)]*(m-1)))
    # non-alternating: O_I(n,2)-orbits on u in {1,3}^n, action u -> M^T u mod 4
    bases=_orth_bases(n)
    U=list(itertools.product([1,3], repeat=n))
    unseen=set(U); orbits=[]
    while unseen:
        u=next(iter(unseen))
        orb=set()
        for M in bases:
            up=tuple(sum(M[i][j]*u[i] for i in range(n))%4 for j in range(n))
            orb.add(up)
        unseen-=orb
        orbits.append(min(orb))
    for u in orbits:
        res.append(MG(tuple([2]*n), tuple(u), {}))
    _elem_cache[n]=res
    return res

# ---------- brute force 2-groups (non-elementary) ----------
def forms_2group(mods):
    """yield all MG forms on given 2-group mods"""
    r=len(mods)
    a_ranges=[]
    for n in mods:
        ar=[a for a in range(n*n) if (2*a)%n==0]
        a_ranges.append(ar)
    c_pairs=[(i,j,gcd(mods[i],mods[j])) for i in range(r) for j in range(i+1,r)]
    c_ranges=[range(g) for (_,_,g) in c_pairs]
    for avec in itertools.product(*a_ranges):
        for cvec in itertools.product(*c_ranges):
            c={}
            for (i,j,g),v in zip(c_pairs,cvec):
                if v: c[(i,j)]=v
            yield MG(mods, avec, c)

def dedupe_2group(mods, verbose=False):
    reps=[]
    buckets={}
    for g in forms_2group(mods):
        if not g.is_nondegenerate(): continue
        vd=tuple(sorted(g.value_dist().items()))
        found=None
        for h in buckets.get(vd,[]):
            if isometry_search(g,h) is not None:
                found=h; break
        if found is None:
            reps.append(g)
            buckets.setdefault(vd,[]).append(g)
    return reps

def enum_2group_by_type(mods):
    if all(m==2 for m in mods):
        return elem2_reps(len(mods))
    return dedupe_2group(mods)

# ---------- odd p-groups ----------
def odd_reps(p, mods):
    """mods are powers of p; use Theorem thm:odd classification.
    For each k with m_k>0 choose delta_k in {+1,-1} (Legendre class of determinant).
    Representative diagonal: product of u_i classes = delta_k."""
    # find levels
    exps=sorted(set(mods))
    # nonresidue
    nr=None
    for a in range(2,p):
        if pow(a,(p-1)//2,p)==p-1:
            nr=a; break
    res=[]
    for deltas in itertools.product([1,-1], repeat=len(exps)):
        blocks=[]
        for k,delta in zip(exps,deltas):
            m=mods.count(k)
            for i in range(m):
                u = 1
                if i==0 and delta==-1:
                    u = nr
                blocks.append(('U',p,k,u))
        res.append(MG.from_blocks(blocks))
    return res

def all_classes(N):
    """return list of MG isoclasses of order N"""
    allc=[]
    primes=[2,3,5,7,11,13,17,19,23,29,31]
    for mods in abelian_types(N):
        comps={}
        for m in mods:
            pr=None
            for q in primes:
                if m%q==0: pr=q; break
            comps.setdefault(pr,[]).append(m)
        rep_lists=[]
        for pr, ms in comps.items():
            if pr==2:
                r=enum_2group_by_type(tuple(sorted(ms)))
            else:
                ks=[]
                for m in ms:
                    k=0; t=m
                    while t%pr==0: t//=pr; k+=1
                    ks.append(k)
                r=odd_reps(pr, tuple(sorted(ks)))
            rep_lists.append(r)
        for combo in itertools.product(*rep_lists):
            allc.append(direct_sum(list(combo)))
    return allc

if __name__=="__main__":
    for N in range(1,33):
        cls=all_classes(N)
        # dedupe (should be distinct already)
        print("N=%d: %d classes"%(N,len(cls)), flush=True)
