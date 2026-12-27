import json, time, sys, os
from multiprocessing import Pool
from fractions import Fraction
from collections import Counter, defaultdict
from sage.all import *
import lib17 as L
from analyze_lib import *
from isotropic_general import isotropic_subgroups_general

def matrix_to_list(M):
    return [[int(M[i,j]) for j in range(M.ncols())] for i in range(M.nrows())]
def frac_str(x):
    x = Fraction(x)
    return str(x.numerator) if x.denominator==1 else f"{x.numerator}/{x.denominator}"

def analyze_type_general(comps):
    comps=tuple(comps)
    G=block_diagonal_matrix([L.cartan(c) for c in comps])
    n=G.nrows(); det=int(G.det()); m=int(round((det//8)**0.5))
    Q=L.QuadModule(G)
    subs=isotropic_subgroups_general(Q,m)
    S=norm2_classes(G,Q)
    fullH=[]
    for H in subs:
        addQ,qQ,reps,cosets,coset_of,Hperp=Q.quotient(H)
        if not is_target_quotient(addQ,qQ): continue
        if len(H & S)==0:
            fullH.append(H)
    info=dict(comps=list(comps), m=m, detR=det, isoH=len(subs), S=len(S), nfullH=len(fullH))
    if not fullH:
        return info
    perms=L.out_generators(comps)
    grp=L.generate_group(perms,n,limit=200000)
    outo=L.out_order_formula(comps)
    assert len(grp)==outo,(comps,len(grp),outo)
    wR=L.weyl_order(comps); rootsR=L.roots_count_R(comps)
    mp_list=[Q.perm_on_module(p) for p in grp]
    remaining=set(fullH); orbit_reps=[]
    while remaining:
        H0=next(iter(remaining))
        orbit={frozenset(mp[h] for h in H0) for mp in mp_list}
        assert orbit <= set(fullH)
        rep=min(orbit,key=lambda H:tuple(sorted(H)))
        remaining-=orbit
        orbit_reps.append((rep,len(orbit)))
    orbit_reps.sort(key=lambda x:tuple(sorted(x[0])))
    records=[]
    for H,orbitsize in orbit_reps:
        addQ,qQ,reps,cosets,coset_of,Hperp=Q.quotient(H)
        assert is_target_quotient(addQ,qQ)
        S_idx=[]; sigmas=[]
        for pidx,mp in enumerate(mp_list):
            if {mp[h] for h in H}==set(H):
                S_idx.append(pidx)
                sigma=tuple(coset_of[mp[r]] for r in reps)
                assert sorted(sigma)==list(range(8))
                for i in range(8):
                    assert qQ[sigma[i]]==qQ[i]
                    for j in range(8):
                        assert sigma[addQ[i][j]]==addQ[sigma[i]][sigma[j]]
                sigmas.append(sigma)
        assert len(S_idx)*orbitsize==len(grp)
        image=set(sigmas)
        assert len(image) in (1,2)
        action_trivial=(len(image)==1)
        invol_nontriv=[]; nontriv_orders=Counter()
        for pidx,sigma in zip(S_idx,sigmas):
            if sigma!=tuple(range(8)):
                o=L.perm_order(grp[pidx]); nontriv_orders[o]+=1
                if o==2: invol_nontriv.append(pidx)
        status='non_surjective' if action_trivial else ('split' if invol_nontriv else 'surjective_non_split')
        B,GL=build_L_gram(G,Q,H)
        rec=dict(comps=list(comps), m=m, detR=det, roots=rootsR, W=wR, Out=outo,
                 orbit_size=orbitsize, stab=len(S_idx), image_order=len(image),
                 action_trivial=bool(action_trivial), status=status,
                 nontriv_orders={str(k):int(v) for k,v in sorted(nontriv_orders.items())},
                 invol_nontriv=len(invol_nontriv),
                 OL=wR*len(S_idx), OSharp=wR*len(S_idx)//len(image),
                 H=sorted(int(x) for x in H),
                 glue=[[frac_str(Q.keys[h][i]) for i in range(n)] for h in sorted(H) if h!=0],
                 GL=matrix_to_list(GL))
        if status=='split':
            p=grp[invol_nontriv[0]]
            assert L.perm_order(p)==2
            M=section_from_perm(G,Q,H,B,p)
            assert M*M==identity_matrix(n)
            rec['section']=matrix_to_list(M)
            rec['section_perm']=list(p)
        records.append(rec)
    info['Out']=outo; info['W']=wR; info['roots']=rootsR; info['records']=records
    return info

def main():
    t0=time.time()
    types=[]
    for m in [5,6,7,8]:
        types += [tuple(t[0]) for t in L.enumerate_ADE_types(23,8*m*m) if t[2]==m]
    print("types",len(types),flush=True)
    results=[]
    with Pool(4) as pool:
        for i,res in enumerate(pool.imap_unordered(analyze_type_general, types, chunksize=1)):
            results.append(res)
            if res.get('nfullH',0)>0 or (i%10==0):
                print(f"[{i+1}/{len(types)}] m={res['m']} R={'+'.join(res['comps'])} iso={res['isoH']} S={res['S']} fullH={res['nfullH']} t={time.time()-t0:.1f}", flush=True)
            # checkpoint
            if (i+1)%20==0:
                json.dump(results, open('m5678_partial.json','w'))
    json.dump(results, open('m5678_results.json','w'))
    allrecs=[]
    for r in results:
        for rec in r.get('records',[]):
            rec['type_index']=len(allrecs); allrecs.append(rec)
    json.dump(dict(types=results, records=allrecs), open('fullroot_m5678.json','w'))
    print("DONE total classes", len(allrecs), "time", time.time()-t0, flush=True)
    bym=defaultdict(Counter)
    for rec in allrecs: bym[rec['m']][rec['status']]+=1
    for m in sorted(bym): print("m",m,dict(bym[m]),flush=True)
    total=sum((QQ(1)/QQ(rec['OL']) for rec in allrecs), QQ(0))
    print("sum 1/|O|", total, float(total), flush=True)
    for rec in allrecs:
        print(f"m={rec['m']} R={'+'.join(rec['comps'])} roots={rec['roots']} orb={rec['orbit_size']} stab={rec['stab']} img={rec['image_order']} {rec['status']} |O|={rec['OL']} invol={rec['invol_nontriv']}", flush=True)

if __name__=='__main__': main()
