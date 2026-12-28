import json, time, sys
from multiprocessing import Pool
from fractions import Fraction
from collections import Counter
from sage.all import *
import lib17 as L
from analyze_lib import *

def matrix_to_list(M):
    return [[int(M[i,j]) for j in range(M.ncols())] for i in range(M.nrows())]

def frac_str(x):
    x = Fraction(x)
    if x.denominator == 1: return str(x.numerator)
    return f"{x.numerator}/{x.denominator}"

def analyze_type(comps):
    comps = tuple(comps)
    G = block_diagonal_matrix([L.cartan(c) for c in comps])
    n = G.nrows(); det = int(G.det())
    m = int(round((det//8)**0.5))
    Q = L.QuadModule(G)
    Hlist = full_H_list(G,Q,m)
    if not Hlist:
        return None
    perms = L.out_generators(comps)
    grp = L.generate_group(perms, n, limit=100000)
    outo = L.out_order_formula(comps)
    assert len(grp)==outo, (comps, len(grp), outo)
    wR = L.weyl_order(comps)
    rootsR = L.roots_count_R(comps)
    mp_list = [Q.perm_on_module(p) for p in grp]
    # orbit decomposition
    remaining = set(Hlist)
    orbit_reps = []
    while remaining:
        H0 = next(iter(remaining))
        orbit = {frozenset(mp[h] for h in H0) for mp in mp_list}
        assert orbit <= set(Hlist)
        rep = min(orbit, key=lambda H: tuple(sorted(H)))
        remaining -= orbit
        orbit_reps.append((rep, len(orbit)))
    orbit_reps.sort(key=lambda x: tuple(sorted(x[0])))
    records=[]
    for H, orbitsize in orbit_reps:
        assert len(H)*orbitsize*sum(1 for _ in [0]) >= 0
        # quotient and target
        if m == 1:
            # H=0, A_L = A_R
            assert Q.N==8 and Q.invariants==(2,2,2) and Q.qdist==TARGET_QDIST
            addQ,qQ,reps,cosets,coset_of,Hperp = Q.quotient(H)
        else:
            addQ,qQ,reps,cosets,coset_of,Hperp = Q.quotient(H)
        assert is_target_quotient(addQ,qQ)
        # stabilizer
        S_idx = []
        sigmas = []
        for pidx, mp in enumerate(mp_list):
            if {mp[h] for h in H} == set(H):
                S_idx.append(pidx)
                sigma=[]
                for r in reps:
                    sigma.append(coset_of[mp[r]])
                sigma=tuple(sigma)
                assert sorted(sigma)==list(range(8))
                for i in range(8):
                    assert qQ[sigma[i]]==qQ[i]
                    for j in range(8):
                        assert sigma[addQ[i][j]]==addQ[sigma[i]][sigma[j]]
                sigmas.append(sigma)
        assert len(S_idx)*orbitsize == len(grp), (comps, len(S_idx), orbitsize, len(grp))
        image = set(sigmas)
        assert len(image) in (1,2), (comps, len(image))
        action_trivial = (len(image)==1)
        # involution candidates acting nontrivially
        invol_nontriv = []
        nontriv_orders = Counter()
        for pidx, sigma in zip(S_idx, sigmas):
            if sigma != tuple(range(8)):
                o = L.perm_order(grp[pidx])
                nontriv_orders[o]+=1
                if o==2:
                    invol_nontriv.append(pidx)
        if action_trivial:
            status='non_surjective'
        elif invol_nontriv:
            status='split'
        else:
            status='surjective_non_split'
        # basis and Gram
        if m==1:
            B = identity_matrix(QQ,n); GL=G
        else:
            B, GL = build_L_gram(G,Q,H)
        rec = dict(comps=list(comps), m=m, detR=det, roots=rootsR, W=wR, Out=outo,
                   orbit_size=orbitsize, stab=len(S_idx), image_order=len(image),
                   action_trivial=bool(action_trivial), status=status,
                   nontriv_orders={str(k):int(v) for k,v in sorted(nontriv_orders.items())},
                   invol_nontriv=len(invol_nontriv),
                   OL=wR*len(S_idx), OSharp=wR*len(S_idx)//len(image),
                   H=sorted(int(x) for x in H),
                   glue=[[frac_str(Q.keys[h][i]) for i in range(n)] for h in sorted(H) if h!=0],
                   GL=matrix_to_list(GL))
        if status=='split':
            p = grp[invol_nontriv[0]]
            assert L.perm_order(p)==2
            M = section_from_perm(G,Q,H,B,p)
            assert M*M == identity_matrix(n)
            rec['section']=matrix_to_list(M)
            rec['section_perm']=list(p)
        records.append(rec)
    return dict(comps=list(comps), m=m, detR=det, ntypes=1,
                nfullH=len(Hlist), norbits=len(records),
                out_order=outo, W=wR, roots=rootsR, records=records)

def main():
    t0=time.time()
    recs = json.load(open('mass_m1234.json'))
    todo = [tuple(r['comps']) for r in recs if r['fullH']>0]
    print("types to analyze:", len(todo), flush=True)
    with Pool(4) as pool:
        res = pool.map(analyze_type, todo, chunksize=1)
    res = [r for r in res if r is not None]
    allrecs=[]
    for r in res:
        for rec in r['records']:
            rec['type_index']=len(allrecs)
            allrecs.append(rec)
    json.dump(dict(types=res, records=allrecs), open('fullroot_m1234.json','w'))
    # summary
    print("total types:", len(res), "total orbits/classes:", len(allrecs), flush=True)
    bym=defaultdict(Counter)
    for rec in allrecs:
        bym[rec['m']][rec['status']]+=1
    for m in sorted(bym):
        print("m=",m, "classes:", sum(bym[m].values()), dict(bym[m]), flush=True)
    # mass check
    total=QQ(0)
    for rec in allrecs:
        total += QQ(1)/QQ(rec['OL'])
    print("sum 1/|O(L)| over found classes:", total, float(total), flush=True)
    # print compact table
    for rec in allrecs:
        print(f"{rec['type_index']:3d} m={rec['m']} R={'+'.join(rec['comps']):32s} roots={rec['roots']:4d} orb={rec['orbit_size']:3d} stab={rec['stab']:3d} img={rec['image_order']} {rec['status']:22s} |O|={rec['OL']} invol_nontriv={rec['invol_nontriv']}", flush=True)
    print("time", time.time()-t0, flush=True)

if __name__=='__main__':
    main()
