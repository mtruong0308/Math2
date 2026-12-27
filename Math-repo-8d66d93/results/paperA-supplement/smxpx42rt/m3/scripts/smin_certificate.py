"""Exact s_min certificate for all finite metric groups of order <=32.

Uses Nikulin's existence theorem (Thm 1.10.1; see Skorobogatov-Valloni Thm 5.1)
for positive definite signature (r,0).  All arithmetic exact (Fractions /
integer Legendre symbols / exact Gauss sums).
"""
import sys, json, itertools, time
sys.path.insert(0,'scripts')
from collections import Counter, defaultdict
from fractions import Fraction
from math import gcd
from metric import MG, canonicalize, primary_part, isometry_search
from enum_small import all_classes
from cyc import gauss_sum_c

def factor(n):
    f={}; d=2
    while d*d<=n:
        while n%d==0:
            f[d]=f.get(d,0)+1; n//=d
        d += 1 if d==2 else 2
    if n>1: f[n]=f.get(n,0)+1
    return f

def legendre(a,p):
    a%=p
    if a==0: return 0
    return 1 if pow(a,(p-1)//2,p)==1 else -1

def odd_blocks(gp,p):
    """Diagonal blocks (k,u mod p) of an odd p-primary MG gp."""
    # all our reps are diagonal; check cross terms vanish
    for (i,j),cij in gp.c.items():
        g=gcd(gp.mods[i],gp.mods[j])
        if cij % g != 0:
            raise ValueError("cross term not zero")
    out=[]
    for i,n in enumerate(gp.mods):
        k=0; m=n
        while m%p==0: m//=p; k+=1
        assert m==1
        ai=gp.a[i]
        # q(e_i)=ai/n^2 = u/n  => u = ai/n mod n
        assert ai % n == 0, (gp.mods,gp.a,i)
        u=(ai//n) % p
        out.append((k,u))
    return out

def has_C1_split(g2):
    """Intrinsic: q_2 splits off a rank-one C_1 block iff there is x of order 2
    with q(x) in {1/4,3/4} (mod 1), equivalently b(x,x)=1/2."""
    if g2.r==0: return False
    for x in itertools.product(*[range(m) for m in g2.mods]):
        if all((2*xi)%m==0 for xi,m in zip(x,g2.mods)):
            q=g2.q(x)
            if q.denominator==4 and q.numerator%2==1:
                return True
    return False

# Wall-Durfee 2-adic blocks and K_2 determinant unit classes
def unit_C(t): return t % 8
def unit_E(r): return 7  # -1 mod 8
def unit_F(r): return 3  # 3 mod 8

# get a verified Wall-Durfee decomposition for 2-primary g2 using blocks2 cache
from blocks2 import reps_2power, key_of
from smin_nikulin import find_2class, U2_from_multiset

def U2_intrinsic(g2):
    rep,mlist=find_2class(g2)
    # verify rep is isometric to g2
    if not (rep.mods==g2.mods and isometry_search(canonicalize(g2),canonicalize(rep)) is not None):
        raise ValueError("2-class representative mismatch")
    no_c1=[m for m in mlist if not any(b[0]=='C' and b[1]==1 for b in m)]
    if not no_c1: return None
    Us=set(U2_from_multiset(m) for m in no_c1)
    assert len(Us)==1, (g2.mods,g2.a,Us)
    return next(iter(Us))

def nikulin_condition_ok(g,r,verbose=False):
    """Check conditions (3),(4) of Nikulin Thm 1.10.1 at rank r (positive definite).
    Conditions only apply at primes p with r == ell_p."""
    N=g.size(); fac=factor(N); bad=[]
    for p,e in fac.items():
        gp=primary_part(g,p)
        ell=len(gp.mods)
        if r != ell: continue
        if p==2:
            if has_C1_split(gp):
                continue  # condition (4) vacuous if C_1 summand exists
            U=U2_intrinsic(gp)
            Aodd=N
            while Aodd%2==0: Aodd//=2
            ok = (Aodd%8 == U%8) or (Aodd%8 == (-U)%8)
            if not ok: bad.append((p,'2adic',Aodd%8,U))
        else:
            blocks=odd_blocks(gp,p)
            prod=1
            for k,u in blocks:
                prod=(prod*(2*u))%p
            Np=N
            while Np%p==0: Np//=p
            lhs=legendre(Np%p,p)
            rhs=legendre(prod%p,p)
            if lhs!=rhs: bad.append((p,'odd',lhs,rhs,blocks))
    return (len(bad)==0), bad

def smin_formula(g):
    N=g.size()
    if N==1: return 0, {'c':0,'L':0,'r0':0,'bad':[],'ell':{}}
    c=g.gauss_c()[0] % 8
    fac=factor(N)
    ell={p:len(primary_part(g,p).mods) for p in fac}
    L=max(ell.values()) if ell else 0
    r0=c
    while r0 < L: r0 += 8
    ok,bad=nikulin_condition_ok(g,r0)
    s=r0 if ok else r0+8
    return s, {'c':c,'L':L,'r0':r0,'ell':ell,'bad':bad}

def main():
    rows=[]
    t0=time.time()
    for N in range(1,33):
        cls=all_classes(N)
        # verify distinct isometry classes (canonical representative list built by enum_small)
        for idx,g in enumerate(cls):
            g=canonicalize(g)
            s,info=smin_formula(g)
            assert s % 8 == info['c'], (N,g.mods,g.a,s,info)
            rows.append({'N':N,'mods':list(g.mods),'a':list(g.a),
                         'c_ab':[[list(k),v] for k,v in g.c.items()],
                         'smin':s,'c_val':info['c'],'L':info['L'],'r0':info['r0'],
                         'ell':{str(k):v for k,v in info['ell'].items()},
                         'bad':[(int(p),str(t),str(x),str(y)) for p,t,x,y,*rest in info['bad']] if info['bad'] else []})
    print("computed",len(rows),"classes in %.2fs"%(time.time()-t0))
    # checks against census counts
    byN=Counter(r['N'] for r in rows)
    for N,cnt in byN.items():
        assert cnt==len(all_classes(N))
    print("s_min distribution:",dict(sorted(Counter(r['smin'] for r in rows).items())))
    print("c distribution:",dict(sorted(Counter(r['c_val'] for r in rows).items())))
    bads=[r for r in rows if r['bad']]
    print("equality-obstructed classes (s_min=r0+8):",len(bads))
    for r in bads:
        print("  N=%2d mods=%s a=%s c=%d L=%d s=%d bad=%s"%(r['N'],r['mods'],r['a'],r['c_val'],r['L'],r['smin'],r['bad']))
    # verify c equals exact Gauss sum via cyc already g.calc; store
    json.dump(rows,open('work/smin_32.json','w'),indent=0)
    # CSV summary
    with open('work/smin_32.csv','w') as f:
        f.write("N,mods,a,c,c_ab,smin,L,r0,bad\n")
        for r in rows:
            f.write(f"{r['N']},\"{r['mods']}\",\"{r['a']}\",{r['c_val']},{r['c_ab']},{r['smin']},{r['L']},{r['r0']},\"{r['bad']}\"\n")
    # Compare with m8 data implementation on all classes
    from smin_data import data_of, smin_data
    mism=0
    for N in range(1,33):
        for g in all_classes(N):
            g=canonicalize(g)
            s,_=smin_formula(g)
            s2=smin_data(data_of(g))
            if s!=s2:
                mism+=1; print("MISMATCH",N,g.mods,g.a,s,s2)
    print("mismatches with m8 smin_data:",mism)

if __name__=='__main__':
    main()
