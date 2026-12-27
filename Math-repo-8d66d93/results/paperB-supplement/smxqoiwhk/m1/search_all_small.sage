from sage.all import *
from collections import Counter
exec(open('search_lib.sage').read())

def candidate_types(maxdet=128):
    comps=[]
    for n in range(1,16): comps.append((f'A{n}',n,n+1))
    for n in range(4,16): comps.append((f'D{n}',n,4))
    comps += [('E6',6,3),('E7',7,2),('E8',8,1)]
    results=[]
    def rec(start, rem, cur, det):
        if rem==0:
            if det%8==0:
                q=det//8; m=int(round(q**0.5))
                if m*m==q and det<=maxdet:
                    results.append((tuple(cur),det,m))
            return
        for i in range(start,len(comps)):
            name,rk,d=comps[i]
            if rk<=rem:
                rec(i, rem-rk, cur+[name], det*d)
    rec(0,15,[],1)
    return results

def analyze_H(comps,H,G,R,keys,idx,outs,rootcountR,target=2):
    n=G.nrows(); zero=tuple(QQ(0) for _ in range(n))
    h0=next(iter(H))
    # H^perp
    Hl=list(H)
    Hperp=[k for k in keys if all(QQ(inner_G(k,G,h)).denominator()==1 for h in H)]
    if len(Hperp)//len(H)!=8: return None
    # reps mod H
    used=set(); reps=[]
    for k in Hperp:
        if k in used: continue
        reps.append(k)
        for h in Hl: used.add(add_key(k,h))
    qd=Counter(qval_key(k,G) for k in reps)
    typ=is_delta(qd)
    if typ!=target: return None
    # stabiliser
    stab=[]
    for P in outs:
        ok=True
        for h in Hl:
            if act_h:=matvec_row(h,P):
                if act_h not in H: ok=False; break
        if ok: stab.append(P)
    # action on A_L=H^perp/H
    nontriv_elems=[]
    for P in stab:
        nt=False
        for u in reps:
            up=matvec_row(u,P)
            if up not in H and add_key(up,Hl[0]) not in H if len(Hl)>1 else True:
                pass
        # simpler: check up mod H != u mod H
        for u in reps:
            up=matvec_row(u,P)
            # find if up == u+h for some h in H
            eq=False
            for h in Hl:
                if up==add_key(u,h): eq=True; break
            if not eq:
                nt=True; break
        if nt: nontriv_elems.append(P)
    action_trivial=(len(nontriv_elems)==0)
    # involutions in stab acting nontrivially
    invol_nontriv=[P for P in nontriv_elems if P*P==identity_matrix(ZZ,n)]
    # root count L
    gluing=[vector(QQ,h) for h in H if h!=zero]
    L=R.overlattice(gluing)
    nroots=len(L.short_vectors(3)[2])
    full = (nroots==rootcountR)
    return dict(H=H,qd=dict(qd),stab_size=len(stab),action_trivial=action_trivial,
                invol_nontriv=len(invol_nontriv),nroots=nroots,fullroot=full,
                L=L,stab=stab,nontriv=nontriv_elems)

def run(maxdet=128,maxout=2000):
    types=candidate_types(maxdet)
    print('num types',len(types))
    found_items=[]
    for comps,det,m in types:
        G=gram_of(comps); n=G.nrows(); R=IntegralLattice(G)
        outs,trunc=out_group(comps,G,limit=maxout)
        if trunc:
            print('SKIP big Out',comps,'det',det,'m',m); continue
        # order of Out
        D,keys=disc_keys(R); idx={k:i for i,k in enumerate(keys)}
        # need generator closure add_key
        subs=all_isotropic_subgroups(keys,G,m,add_key)
        rc=roots_count_R(comps)
        seen_classes=set()
        for H in subs:
            res=analyze_H(comps,H,G,R,keys,idx,outs,rc)
            if res is None: continue
            # record signature of outcome
            key=(res['stab_size'],res['action_trivial'],res['invol_nontriv'],res['nroots'],res['fullroot'],tuple(sorted(res['qd'].items())))
            print(comps,'m',m,'|Out|',len(outs),'H_order',len(H),'stab',res['stab_size'],'acttriv',res['action_trivial'],'invol',res['invol_nontriv'],'nroots',res['nroots'],'Rroots',rc,'full',res['fullroot'],'qd',res['qd'])
            if res['fullroot'] and (res['action_trivial'] or res['invol_nontriv']==0):
                found_items.append((comps,H,res))
        print('  done',comps,'iso subs of order',m,':',len(subs))
    print('SPECIAL CANDIDATES:',len(found_items))
    for comps,H,res in found_items:
        print('**',comps,'H size',len(H),'stab',res['stab_size'],'acttriv',res['action_trivial'],'invol',res['invol_nontriv'],'nroots',res['nroots'])
    return found_items
