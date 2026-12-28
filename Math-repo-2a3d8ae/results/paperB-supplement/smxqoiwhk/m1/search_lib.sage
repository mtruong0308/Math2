from sage.all import *
from collections import Counter, defaultdict
exec(open('lib_lattice.sage').read())

def roots_count_R(comps):
    tot=0
    for c in comps:
        if c[0]=='A': n=int(c[1:]); tot += n*(n+1)
        elif c[0]=='D': n=int(c[1:]); tot += 2*n*(n-1)
        elif c=='E6': tot+=72
        elif c=='E7': tot+=126
        elif c=='E8': tot+=240
        else: raise ValueError(c)
    return tot

def out_generators(comps, G):
    n=sum(cartan(c).nrows() for c in comps)
    offsets=[]; off=0
    for c in comps:
        rk=cartan(c).nrows(); offsets.append(off); off+=rk
    gens=[]
    for c,r in zip(comps,offsets):
        rk=cartan(c).nrows()
        if c[0]=='A' and rk>=2:
            gens.append(embed_block(n,r,diag_inv_A(rk)))
        elif c[0]=='D' and rk>=5:
            gens.append(embed_block(n,r,diag_inv_D(rk)))
        elif c=='E6':
            gens.append(embed_block(n,r,diag_inv_E6()))
        elif c=='D4':
            # S3 on outer nodes local 0,2,3 center 1
            P1=identity_matrix(ZZ,4); P1[0,0]=0;P1[2,2]=0;P1[0,2]=1;P1[2,0]=1
            P2=identity_matrix(ZZ,4); P2[0,0]=0;P2[3,3]=0;P2[0,3]=1;P2[3,0]=1
            gens.append(embed_block(n,r,P1)); gens.append(embed_block(n,r,P2))
    groups=defaultdict(list)
    for c,r in zip(comps,offsets): groups[c].append((r,cartan(c).nrows()))
    for c,lst in groups.items():
        for t in range(len(lst)-1):
            r1,k=lst[t]; r2,_=lst[t+1]
            gens.append(block_swap(n,r1,r2,k))
    ded=[]
    for P in gens:
        if P not in ded:
            assert isometry_check(G,P), (comps,P)
            ded.append(P)
    return ded

def out_group(comps,G,limit=20000):
    gens=out_generators(comps,G)
    n=G.nrows()
    I=identity_matrix(ZZ,n)
    group={tuple(I.list()): I}
    frontier=[I]
    while frontier and len(group)<limit:
        cur=[]
        for A in frontier:
            for P in gens:
                B=A*P
                t=tuple(B.list())
                if t not in group:
                    group[t]=B; cur.append(B)
                    if len(group)>=limit: break
            if len(group)>=limit: break
        frontier=cur
    return list(group.values()), (len(group)>=limit)

def closure_keys(gens_keys, add_key, max_order=None):
    n=len(gens_keys[0])
    zero=tuple(QQ(0) for _ in range(n))
    S={zero}
    queue=[zero]
    while queue:
        x=queue.pop()
        for g in gens_keys:
            y=add_key(x,g)
            if y not in S:
                S.add(y); queue.append(y)
                if max_order is not None and len(S)>max_order:
                    return None
    return frozenset(S)

def all_isotropic_subgroups(keys, G, order, add_key):
    # enumerate isotropic subgroups of exact order, by closure extending from isotropic elements
    zero=tuple(QQ(0) for _ in range(len(keys[0])))
    iso=[k for k in keys if qval_key(k,G)==0]
    # subgroups by order up to order
    subs={1: {frozenset([zero])}}
    # build by adding generators, process elements by order? general group may non-exponent2; closure handles
    changed=True
    # maintain all subgroups of order <= target that are isotropic
    allsubs=set([frozenset([zero])])
    # iterate elements repeatedly
    for x in iso:
        if x==zero: continue
        current=list(allsubs)
        for S in current:
            if x in S: continue
            T=closure_keys(list(S)+[x], add_key, max_order=order)
            if T is None: continue
            if len(T)>order: continue
            # check isotropic all elements
            if all(qval_key(t,G)==0 for t in T):
                allsubs.add(T)
    return [S for S in allsubs if len(S)==order]
