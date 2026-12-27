from sage.all import *
from collections import Counter
from fractions import Fraction as F
exec(open('lib_lattice.sage').read())

def analyze_type(comps, verbose=False):
    G=gram_of(comps); n=sum(cartan(c).nrows() for c in comps)
    R=IntegralLattice(G)
    D,keys=disc_keys(R)
    order=len(keys)
    # find m, check det
    det=int(G.det()); 
    assert det%8==0
    m2=det//8; m=int(round(m2**0.5)); assert m*m==m2
    # map key to index
    idx={k:i for i,k in enumerate(keys)}
    # isotropic elements
    iso=[k for k in keys if qval_key(k,G)==0]
    # build Out generators (matrices in standard coords)
    # offsets
    offsets=[]; off=0
    for c in comps:
        rk=cartan(c).nrows(); offsets.append(off); off+=rk
    gens=[]
    # diagram involutions
    for c,r in zip(comps,offsets):
        rk=cartan(c).nrows()
        P=None
        if c[0]=='A' and rk>=2: P=diag_inv_A(rk)
        elif c[0]=='D' and rk>=5: P=diag_inv_D(rk)
        elif c=='E6': P=diag_inv_E6()
        # D4 handled separately: generate S3 by outer swaps
        elif c=='D4':
            # outer nodes local 0,2,3 with center 1
            for perm in [{0:2,2:0,1:1,3:3},{0:3,3:0,1:1,2:2}]:
                Q=matrix(ZZ,4,4,0)
                for i,j in perm.items(): Q[j,i]=1
                gens.append(embed_block(n,r,Q))
            continue
        if P is not None:
            gens.append(embed_block(n,r,P))
    # permutations of identical components: adjacent swaps within groups
    from collections import defaultdict
    groups=defaultdict(list)
    for c,r in zip(comps,offsets): groups[c].append((r,cartan(c).nrows()))
    for c,lst in groups.items():
        for t in range(len(lst)-1):
            r1,k=lst[t]; r2,_=lst[t+1]
            gens.append(block_swap(n,r1,r2,k))
    # dedupe and verify
    ded=[]
    for P in gens:
        if P not in ded:
            assert isometry_check(G,P), (comps,P)
            ded.append(P)
    gens=ded
    # BFS Out group
    I=identity_matrix(ZZ,n)
    group={tuple(I.list()): I}
    frontier=[I]
    limit=200000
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
    outs=list(group.values())
    return dict(comps=comps,G=G,n=n,R=R,D=D,keys=keys,idx=idx,m=m,iso=iso,gens=gens,outs=outs)

print('START')
if True:
    comps=['A1','D6','D8']
    dat=analyze_type(comps)
    G=dat['G']; keys=dat['keys']; idx=dat['idx']; iso=dat['iso']; outs=dat['outs']; m=dat['m']
    print('comps',comps,'det',G.det(),'m',m,'#elements',len(keys),'#iso',len(iso),'#Out',len(outs))
    def act_key(k,P): return matvec_row(k,P)
    def subgroup_order2(h):
        return frozenset([tuple(QQ(0) for _ in range(len(h))), h])
    def subgroup_closure(gens_keys, G, keys, idx):
        zero=tuple(QQ(0) for _ in range(len(keys[0])))
        S={zero}
        queue=[zero]
        # generators may not span full; use additive closure mod? Since group exponent maybe; add elements repeatedly
        while queue:
            x=queue.pop()
            for g in gens_keys:
                y=add_key(x,g)
                if y not in S:
                    if y not in idx: raise Exception('not in group')
                    S.add(y); queue.append(y)
        return frozenset(S)
    # For each iso h, H order 2
    results=[]
    for h in iso:
        if all(x==0 for x in h): continue
        H=frozenset([tuple(QQ(0) for _ in range(len(h))),h])
        # check H subgroup (order2 automatic)
        # H^perp
        Hperp=[k for k in keys if QQ(inner_G(k,G,h)).denominator()==1]
        # quotient order
        if len(Hperp)//2 != 8: continue
        # q distribution quotient: pick reps modulo H
        qd=Counter()
        used=set()
        reps=[]
        for k in Hperp:
            if k in used: continue
            reps.append(k); used.add(k); used.add(add_key(k,h))
        for k in reps:
            qd[qval_key(k,G)] += 1
        typ=is_delta(qd)
        if typ!=2: continue
        # stabiliser in Out
        stab=[]
        for P in outs:
            hp=act_key(h,P)
            if hp==h or hp==tuple(QQ(0) for _ in range(len(h))): # P maps h to h (order2)
                stab.append(P)
        # action on A_L
        act_nontriv=False
        for P in stab:
            for u in reps:
                up=act_key(u,P)
                # check up == u or u+h
                if up!=u and up!=add_key(u,h):
                    act_nontriv=True; break
            if act_nontriv: break
        # root count of L
        L=dat['R'].overlattice([vector(QQ,h)])
        sv=L.short_vectors(3)
        nroots=len(sv[2])
        results.append((h,len(Hperp),dict(qd),len(stab),act_nontriv,nroots,L.determinant()))
    print('found delta32 H order2:',len(results))
    for r in results:
        print(r)
