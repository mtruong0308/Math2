"""
Exhaustive rank-17 positive-definite ADE full-root gluing search
for A_L = Delta_3^1, det(R)=8 m^2 <= 128 (m=1,2,3,4).

All arithmetic is exact (Python fractions.Fraction; Sage only for
discriminant-group lifts and short-vector enumeration).
"""
import time, json
from collections import Counter
from fractions import Fraction
from sage.all import block_diagonal_matrix, IntegralLattice
import lib_rank17 as L

def gram_of(comps):
    return block_diagonal_matrix([L.cartan(c) for c in comps])

def fullroot_root_count(comps, G, Q, H):
    R = IntegralLattice(G)
    if len(H) == 1:
        return L.roots_count_R(comps)
    gluing = [L.key_to_qq(Q.keys[h]) for h in H if h != 0]
    LL = R.overlattice(gluing)
    assert LL.determinant() == 8, LL.determinant()
    gm = LL.gram_matrix()
    assert all(gm[i,i] % 2 == 0 for i in range(gm.nrows()))
    assert gm.is_positive_definite()
    return len(LL.short_vectors(3)[2])

def key_str(key):
    parts=[]
    for x in key:
        if x == 0:
            parts.append('0')
        elif x.denominator == 1:
            parts.append(str(x.numerator))
        else:
            parts.append(f"{x.numerator}/{x.denominator}")
    return '(' + ','.join(parts) + ')'

def glue_str(Q, H):
    # list all nonzero elements of H, each as a rational coordinate vector
    vecs = [Q.keys[h] for h in sorted(H) if h != 0]
    return ' ; '.join(key_str(v) for v in vecs)

def analyze_type(comps, det, m, G, Q, full_HS):
    n = G.nrows()
    gens = L.out_generators(comps)
    grp = L.generate_group(gens, n, limit=10000)
    out_formula = L.out_order_formula(comps)
    assert len(grp) == out_formula
    for p in gens:
        assert L.verify_perm_isometry(G, p)
    mp_list = [Q.perm_on_module(p) for p in grp]
    full_set = set(full_HS)
    remaining = set(full_HS)
    orbits = []
    while remaining:
        H0 = next(iter(remaining))
        orbit = {frozenset(mp[h] for h in H0) for mp in mp_list}
        assert orbit <= full_set
        rep = min(orbit, key=lambda H: tuple(sorted(H)))
        remaining -= orbit
        S = [pidx for pidx, mp in enumerate(mp_list)
             if frozenset(mp[h] for h in rep) == rep]
        assert len(S) * len(orbit) == len(grp)
        addQ, qQ, reps, cosets, coset_of, Hperp = Q.quotient(rep)
        assert len(addQ) == 8
        assert L.module_isometry_exists(addQ, qQ, L.TARGET_Q.add, L.TARGET_Q.q)
        sigmas = []
        invol_nontriv = []
        nontriv_orders = Counter()
        for pidx in S:
            mp = mp_list[pidx]
            sigma = tuple(coset_of[mp[reps[cid]]] for cid in range(8))
            assert sorted(sigma) == list(range(8))
            for i in range(8):
                assert qQ[sigma[i]] == qQ[i]
                for j in range(8):
                    assert sigma[addQ[i][j]] == addQ[sigma[i]][sigma[j]]
            sigmas.append(sigma)
            if sigma != tuple(range(8)):
                o = L.perm_order(grp[pidx])
                nontriv_orders[o] += 1
                if o == 2:
                    invol_nontriv.append(pidx)
        image_order = len(set(sigmas))
        assert image_order in (1, 2)
        action_trivial = (image_order == 1)
        wR = L.weyl_order(comps)
        outo = len(grp)
        stab = len(S)
        oL = wR * stab
        oSharp = oL // image_order
        rec = dict(comps=list(comps), det=det, m=m, n=n,
                   out_order=outo, stab=stab, orbit_size=len(orbit),
                   image_order=image_order, action_trivial=action_trivial,
                   invol_nontriv=len(invol_nontriv),
                   nontriv_orders=dict(nontriv_orders),
                   roots=L.roots_count_R(comps), wR=wR, oL=oL, oSharp=oSharp,
                   H=sorted(rep), glue_keys=[Q.keys[h] for h in sorted(rep) if h != 0],
                   split=(image_order == 2 and len(invol_nontriv) > 0),
                   non_surj=(image_order == 1))
        orbits.append(rec)
    return orbits

def main():
    t0 = time.time()
    types = L.enumerate_ADE_types(17, 128)
    print('=== Exact rank-17 positive-definite ADE full-root gluing search ===')
    print('Target: A_L isometric to Delta_3^1 = ((Z/2)^3, q-values 0^3,(1/4)^3,1/2,3/4).')
    print('Enumeration: all ADE multisets R of rank 17 with det(R)=8 m^2 <= 128 (m=1..4),')
    print('all totally isotropic H <= A_R of order m, quotient H^perp/H isometric to Delta_3^1,')
    print('then retained iff L = R + (preimage of H) has exactly #roots(R) roots (full root lattice).')
    print('num_types', len(types))
    print('num_types_by_m', dict(sorted(Counter(m for _,_,m in types).items())))
    all_orbits = []
    tot_iso = tot_delta = tot_full = 0
    type_rows = []
    for comps, det, m in types:
        t1 = time.time()
        G = gram_of(comps)
        Q = L.QuadModule(G)
        assert Q.N == det
        subs = Q.isotropic_subgroups(m)
        tot_iso += len(subs)
        delta_HS = []
        for H in subs:
            addQ, qQ, reps, cosets, coset_of, Hperp = Q.quotient(H)
            if Counter(qQ) != L.TARGET_Q.qdist:
                continue
            if L.module_isometry_exists(addQ, qQ, L.TARGET_Q.add, L.TARGET_Q.q):
                delta_HS.append(H)
        tot_delta += len(delta_HS)
        full_HS = []
        for H in delta_HS:
            nr = fullroot_root_count(comps, G, Q, H)
            if nr == L.roots_count_R(comps):
                full_HS.append(H)
        tot_full += len(full_HS)
        outo = L.out_order_formula(comps)
        row = dict(comps=list(comps), det=det, m=m, A_invariants=list(Q.invariants),
                   iso_H=len(subs), delta_H=len(delta_HS), full_H=len(full_HS), out_order=outo)
        type_rows.append(row)
        print(f"TYPE {comps} det={det} m={m} |A_R|={Q.N} inv={Q.invariants} |Out|={outo} "
              f"isoH={len(subs)} deltaH={len(delta_HS)} fullH={len(full_HS)}")
        if full_HS:
            orbits = analyze_type(comps, det, m, G, Q, full_HS)
            assert sum(o['orbit_size'] for o in orbits) == len(full_HS)
            for o in orbits:
                o['orbit_index'] = len(all_orbits)
                all_orbits.append(o)
                print(f"  ORBIT {o['orbit_index']}: orbit_size={o['orbit_size']} |Out|={o['out_order']} "
                      f"|Stab|={o['stab']} |image|={o['image_order']} action_trivial={o['action_trivial']} "
                      f"invol_nontriv={o['invol_nontriv']} split={o['split']} non_surj={o['non_surj']}")
                print(f"    m={m} #roots={o['roots']} |W(R)|={o['wR']} |O(L)|={o['oL']} |O#(L)|={o['oSharp']}")
                print(f"    glue_nonzero={glue_str(Q, o['H'])}")
        print(f"  done t={time.time()-t1:.2f}s", flush=True)
    triv_stab = [o for o in all_orbits if o['stab'] == 1]
    triv_action = [o for o in all_orbits if o['action_trivial'] and o['stab'] > 1]
    nonsurj = [o for o in all_orbits if o['image_order'] == 1]
    surj_split = [o for o in all_orbits if o['image_order'] == 2 and o['split']]
    surj_nonsplit = [o for o in all_orbits if o['image_order'] == 2 and not o['split']]
    print('=== SUMMARY ===')
    print('total_ADE_types', len(types))
    print('total_isotropic_H', tot_iso)
    print('total_Delta31_quotient_H', tot_delta)
    print('total_fullroot_H', tot_full)
    print('total_fullroot_Out_orbits', len(all_orbits))
    print('trivial_stabilizer_orbits', len(triv_stab))
    print('trivial_action_nontrivial_stab_orbits', len(triv_action))
    print('all_non_surjective_orbits', len(nonsurj))
    print('surjective_split_orbits', len(surj_split))
    print('surjective_nonsplit_orbits', len(surj_nonsplit))
    print('--- all full-root orbits ---')
    for o in all_orbits:
        print(f"ORBIT {o['orbit_index']}: R={o['comps']} detR={o['det']} m={o['m']} roots={o['roots']} "
              f"|Out|={o['out_order']} orbit={o['orbit_size']} |Stab|={o['stab']} img={o['image_order']} "
              f"acttriv={o['action_trivial']} inv_nontriv={o['invol_nontriv']} split={o['split']} "
              f"non_surj={o['non_surj']} |O(L)|={o['oL']} |O#(L)|={o['oSharp']} "
              f"glue={glue_str(Q, o['H']) if False else o['glue_keys']}")
    with open('search_rank17.json','w') as f:
        json.dump(dict(types=type_rows, orbits=all_orbits), f, default=str, indent=2)
    print('time_seconds', round(time.time()-t0, 2))

if __name__ == '__main__':
    main()
