import sys, itertools
sys.path.insert(0,'.')
from fractions import Fraction
from collections import deque
from enum_small import all_classes
from cyc import gauss_c_list
from metric import MG

def add_mod(g,x,y):
    return tuple((x[i]+y[i])%g.mods[i] for i in range(g.r))

def subgroup_closure(g, gens):
    zero=tuple(0 for _ in range(g.r))
    S={zero}; dq=deque([zero])
    while dq:
        u=dq.popleft()
        for h in gens:
            v=add_mod(g,u,h)
            if v not in S:
                S.add(v); dq.append(v)
    return frozenset(S)

def all_subgroups(g):
    zero=tuple(0 for _ in range(g.r))
    subs={frozenset([zero])}
    changed=True
    # iterate adding elements until closure
    frontier=set(subs)
    while frontier:
        new=set()
        for S in frontier:
            for x in g.elem():
                if x in S: continue
                T=subgroup_closure(g, list(S)+[x])
                if T not in subs:
                    subs.add(T); new.add(T)
        frontier=new
    return subs

def quotient_c(g, K):
    elems=list(g.elem())
    K=set(K)
    Kp=[x for x in elems if all(g.b(x,k)==0 for k in K)]
    # cosets
    unseen=set(Kp); reps=[]
    while unseen:
        x=next(iter(unseen))
        coset={add_mod(g,x,k) for k in K}
        reps.append(x); unseen-=coset
    vals=[g.q(r) for r in reps]
    return gauss_c_list(vals)[0], len(reps)

if __name__=="__main__":
    total=0; bad=0; niso=0
    for N in range(1,33):
        for g in all_classes(N):
            bulk_c=g.gauss_c()[0]
            # anti sign
            cneg=g.neg().gauss_c()[0]
            assert cneg == (-bulk_c)%8, ("neg sign fail", g.mods,g.a,g.c)
            subs=all_subgroups(g)
            for K in subs:
                total+=1
                if all(g.q(k)==0 for k in K):
                    niso+=1
                    cQ,sizeQ=quotient_c(g,K)
                    if cQ!=bulk_c:
                        bad+=1
                        print("COND FAIL",N,g.mods,g.a,g.c,len(K),cQ,bulk_c)
    print("checked",total,"subgroups; isotropic",niso,"condensation mismatches",bad)
