import sys, itertools
sys.path.insert(0,'.')
from fractions import Fraction
from enum_small import all_classes
from metric import find_anti_isometry

def apply_sig(g, sigma, x):
    return tuple(sum(x[t]*sigma[t][k] for t in range(g.r)) % g.mods[k] for k in range(g.r))

def enumerate_characters(elems, add, zero):
    """all homomorphisms from finite abelian group (given as list of elements with add) to {+1,-1}.
    Find cyclic decomposition by brute force: choose generators greedily."""
    # Determine group structure via orders and find generators
    def order(x):
        cur=zero; o=0
        while True:
            cur=add(cur,x); o+=1
            if cur==zero: return o
    # greedy basis with invariant factors
    remaining=set(elems)
    gens=[]; orders=[]
    # find element of max order, then quotient
    # simpler: build homomorphisms by choosing images for a generating set
    # find a generating set: greedily add elements not in subgroup
    def gen_subgroup(gs):
        S={zero}; dq=[zero]
        while dq:
            u=dq.pop()
            for h in gs:
                v=add(u,h)
                if v not in S: S.add(v); dq.append(v)
        return S
    for x in elems:
        if x not in gen_subgroup(gens):
            gens.append(x)
    # relations: for each generator g_i, order n_i; images must satisfy n_i*eps_i = 0 mod 2.
    # enumerate all assignments of ±1 to generators such that homomorphism well-defined:
    # brute force over 2^len(gens), then construct and check multiplicativity
    result=[]
    for signs in itertools.product([1,-1], repeat=len(gens)):
        # extend to all elements by expressing in terms of gens with coefficients?
        # Instead: define via characters: use Smith/relations; simplest verify by BFS consistency
        val={zero:1}
        dq=[zero]; ok=True
        while dq and ok:
            u=dq.pop()
            for gi,g in enumerate(gens):
                # need integer multiple representation; use group structure: add g repeatedly
                # Rather than track coefficients, use fact homomorphism determined by generators
                # and check all relations: enumerate x in group and possible reps is costly.
                pass
        # do direct: for each element find representation as sum m_i g_i; solve by enumeration of coefficients
        # group size small; build map coeff -> elem
        orders_g=[order(g) for g in gens]
        coeff_to_el={}
        for coeffs in itertools.product(*[range(o) for o in orders_g]):
            x=zero
            for c,g in zip(coeffs,gens):
                for _ in range(c): x=add(x,g)
            coeff_to_el[coeffs]=x
        # check well-defined: if same element from different coeffs, require same sign product
        val={}
        ok=True
        for coeffs,x in coeff_to_el.items():
            v=1
            for c,sg in zip(coeffs,signs):
                if c%2==1: v*=sg
            if x in val and val[x]!=v: ok=False; break
            val[x]=v
        if ok and len(val)==len(elems):
            result.append(val)
    return result

def analyze(g, sigma):
    r=g.r; elems=list(g.elem()); zero=tuple(0 for _ in range(r))
    def add(x,y): return tuple((x[i]+y[i])%g.mods[i] for i in range(r))
    K=[x for x in elems if apply_sig(g,sigma,x)==x]
    Pset=set()
    # eta_P: for x in P choose c with x=(1+sigma)c, eta_P(x)=exp(-2 pi i b(c,sigma c))
    etaP={}
    for c in elems:
        x=add(c, apply_sig(g,sigma,c))
        bcs=g.b(c, apply_sig(g,sigma,c))
        assert bcs==0 or bcs==Fraction(1,2), (c,bcs)
        val=1 if bcs==0 else -1
        if x in etaP:
            assert etaP[x]==val, ("etaP not well-defined",x)
        etaP[x]=val
    P=sorted(etaP.keys())
    # characters of K
    chars=enumerate_characters(K, add, zero)
    good=[]
    for eta in chars:
        if all(eta[p]==etaP[p] for p in P):
            s=Fraction(0); nplus=0; nminus=0
            for a in K:
                th=g.q(a)
                assert th==0 or th==Fraction(1,2)
                tt=1 if th==0 else -1
                prod=tt*eta[a]
                s+=prod
                if prod>0: nplus+=1
                else: nminus+=1
            good.append((int(s), nplus, nminus))
    # K/P
    Q=len(K)//len(P)
    return K,P,Q,good,etaP

if __name__=="__main__":
    print("N mods | c | |K| |P| |K/P| | sigs (p-q; p;q) over valid Kramers eta | any p-q=c mod8?")
    for N in [1,4,9,16,25]:
        for g in all_classes(N):
            vd=g.value_dist()
            if not all(vd.get(v,0)==vd.get((-v)%1,0) for v in vd): continue
            sigma=find_anti_isometry(g, want_involution=True)
            if sigma is None: continue
            c=g.gauss_c()[0]
            K,P,Q,good,etaP=analyze(g,sigma)
            sigs=sorted(set(good))
            ok=any((s-c)%8==0 for s,_,_ in sigs)
            print("N=%2d mods=%-15s c=%d |K|=%2d |P|=%2d |K/P|=%2d sigs=%s match=%s"%(N,str(g.mods),c,len(K),len(P),Q,sigs,ok))
