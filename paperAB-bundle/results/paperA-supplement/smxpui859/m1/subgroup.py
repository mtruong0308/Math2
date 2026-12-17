from itertools import product
from fractions import Fraction
from math import isqrt

def elems(mods):
    return list(product(*[range(n) for n in mods]))

def add(x,y,mods):
    return tuple((x[i]+y[i])%mods[i] for i in range(len(mods)))

def neg(x,mods):
    return tuple((-x[i])%mods[i] for i in range(len(mods)))

def smul(k,x,mods):
    return tuple((k*x[i])%mods[i] for i in range(len(mods)))

def closure(gens, mods):
    H={tuple(0 for _ in mods)}
    frontier=[tuple(0 for _ in mods)]
    for g in gens:
        if g in H: continue
        new=set()
        for h in H:
            cur=h
            # powers of g added to h: since finite, generate subgroup <H,g>
            for k in range(1, 10000):
                cur = add(cur, g, mods)
                new.add(cur)
                if cur in H: break
        H = H | new
        # need closure under addition: iteratively add sums
        changed=True
        while changed:
            changed=False
            L=list(H)
            for a in L:
                for b in L:
                    c=add(a,b,mods)
                    if c not in H:
                        H.add(c); changed=True
    return frozenset(H)

def all_subgroups(mods):
    E=elems(mods)
    zero=tuple(0 for _ in mods)
    subs={frozenset([zero])}
    frontier=[frozenset([zero])]
    while frontier:
        H=frontier.pop()
        for g in E:
            if g in H: continue
            K=closure(list(H)+[g], mods)
            if K not in subs:
                subs.add(K); frontier.append(K)
    return subs

def is_metabolic_bil(F):
    """True iff exists subgroup L with b|L=0 and |L|^2=|A|."""
    from math import isqrt
    N=F.size
    s=isqrt(N)
    if s*s!=N: return False
    mods=F.mods
    E=elems(mods)
    # find Lagrangians: subgroup of order s with b(x,y)=0 all x,y in L
    # use recursion over subgroups via closure; prune by size
    zero=tuple(0 for _ in mods)
    # BFS with memo of subgroups
    seen=set()
    stack=[frozenset([zero])]
    while stack:
        H=stack.pop()
        if H in seen: continue
        seen.add(H)
        if len(H)==s:
            # check isotropic
            L=list(H)
            ok=True
            for i,x in enumerate(L):
                for y in L[i:]:
                    if F.b(x,y)!=0:
                        ok=False; break
                if not ok: break
            if ok: return True
        if len(H)>=s: continue
        # extend by one element
        for g in E:
            if g in H: continue
            K=closure(list(H)+[g], mods)
            if len(K)<=s and K not in seen:
                # quick isotropic check on generators? check all pairs in K
                # (H is isotropic by construction path; only need g-orthogonality)
                # We'll only extend isotropic subgroups.
                L=list(K)
                ok=True
                for x in L:
                    if F.b(x,g)!=0: ok=False; break
                if ok:
                    stack.append(K)
    return False

def is_metabolic_quad(F):
    """True iff exists subgroup L with q|L=0 and |L|^2=|A|."""
    from math import isqrt
    N=F.size; s=isqrt(N)
    if s*s!=N: return False
    mods=F.mods; E=elems(mods); zero=tuple(0 for _ in mods)
    seen=set(); stack=[frozenset([zero])]
    while stack:
        H=stack.pop()
        if H in seen: continue
        seen.add(H)
        if len(H)==s:
            if all(F.q(x)==0 for x in H): return True
        if len(H)>=s: continue
        for g in E:
            if g in H: continue
            K=closure(list(H)+[g], mods)
            if len(K)<=s and K not in seen:
                # for q isotropic: need q(x)=0 all x in K
                if all(F.q(x)==0 for x in K):
                    stack.append(K)
    return False
