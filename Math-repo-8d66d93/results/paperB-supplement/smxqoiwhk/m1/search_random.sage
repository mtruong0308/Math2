from sage.all import *
from collections import Counter
import random
exec(open('search_lib.sage').read())

def closure_of(S, x, add_key, max_order):
    # S frozenset, add x; return frozenset or None
    if x in S: return S
    gens=list(S)+[x]
    return closure_keys(gens, add_key, max_order=max_order)

def random_isotropic_subgroup(keys,G,m,add_key,rng):
    zero=tuple(QQ(0) for _ in range(len(keys[0])))
    iso=[k for k in keys if qval_key(k,G)==0 and k!=zero]
    S=frozenset([zero])
    fails=0
    while len(S)<m and fails<200:
        x=rng.choice(iso)
        T=closure_of(S,x,add_key,m)
        if T is not None and len(T)<=m:
            S=T
        else:
            fails+=1
    if len(S)!=m: return None
    # check isotropic (closure elements q=0)
    if not all(qval_key(t,G)==0 for t in S): return None
    return S

def analyze_H_fast(H,G,keys,outs,rootcountR,R,m,target=2):
    n=G.nrows(); zero=tuple(QQ(0) for _ in range(n))
    Hl=list(H)
    # Hperp
    Hperp=[k for k in keys if all(QQ(inner_G(k,G,h)).denominator()==1 for h in Hl)]
    if len(Hperp)//len(H)!=8: return None
    used=set(); reps=[]
    for k in Hperp:
        if k in used: continue
        reps.append(k)
        for h in Hl: used.add(add_key(k,h))
    qd=Counter(qval_key(k,G) for k in reps)
    typ=is_delta(qd)
    if typ!=target: return None
    # stabilizer
    stab=[]
    for P in outs:
        if all(matvec_row(h,P) in H for h in Hl):
            stab.append(P)
    nontriv_elems=[]
    for P in stab:
        nt=False
        for u in reps:
            up=matvec_row(u,P)
            if not any(up==add_key(u,h) for h in Hl):
                nt=True; break
        if nt: nontriv_elems.append(P)
    action_trivial=(len(nontriv_elems)==0)
    invol_nontriv=[P for P in nontriv_elems if P*P==identity_matrix(ZZ,n)]
    return dict(H=H,qd=dict(qd),stab_size=len(stab),action_trivial=action_trivial,
                invol_nontriv=len(invol_nontriv),stab=stab,nontriv=nontriv_elems)

def random_search(comps, samples=300, maxout=100000, seed=1):
    G=gram_of(comps); n=G.nrows(); R=IntegralLattice(G)
    det=int(G.det()); m=int(round((det//8)**0.5))
    outs,trunc=out_group(comps,G,limit=maxout)
    if trunc: return ('skip',comps,det,len(outs))
    D,keys=disc_keys(R); idx={k:i for i,k in enumerate(keys)}
    rng=random.Random(int(seed))
    iso=[k for k in keys if qval_key(k,G)==0]
    if len(iso)==0: return ('noiso',comps,det,len(outs))
    rc=roots_count_R(comps)
    stats=Counter(); specials=[]; seen=set()
    for t in range(samples):
        H=random_isotropic_subgroup(keys,G,m,add_key,rng)
        if H is None: stats['fail']+=1; continue
        if H in seen: stats['dup']+=1; continue
        seen.add(H)
        res=analyze_H_fast(H,G,keys,outs,rc,R,m)
        if res is None: stats['notdelta']+=1; continue
        # root count only if promising
        if res['action_trivial'] or res['invol_nontriv']==0:
            zero=tuple(QQ(0) for _ in range(n))
            gluing=[vector(QQ,h) for h in H if h!=zero]
            L=R.overlattice(gluing)
            nroots=len(L.short_vectors(3)[2])
            full=(nroots==rc)
            stats['special_full' if full else 'special_nonfull']+=1
            if full:
                specials.append((H,res,nroots))
        else:
            stats['split_candidate']+=1
    return ('done',comps,det,m,len(outs),len(keys),dict(stats),[(len(H),res['stab_size'],res['action_trivial'],res['invol_nontriv'],nr) for H,res,nr in specials[:10]])

if True:
    types=[('A1','A1','A1','A1','A1','D5','D5'),
           ('A1','A1','A1','A3','A3','D6'),
           ('A1','A1','A1','D4','D4','D4'),
           ('A1','A1','A3','A3','A7'),
           ('A1','A3','A3','A3','D5'),
           ('A1','A3','A3','D4','D4')]
    for comps in types:
        print(random_search(comps,samples=200,seed=2),flush=True)
