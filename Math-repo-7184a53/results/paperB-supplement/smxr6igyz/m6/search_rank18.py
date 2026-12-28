"""Exhaustive rank-18 positive-definite ADE full-root gluing search
for A_L = A_1^2+ (det 4), det(R)=4 m^2 <= maxdet.
Adapted from smxqrbyrt/m1/search_rank17.py (read-only copy in our dir).
"""
import time, json, sys
from collections import Counter
from fractions import Fraction
from sage.all import block_diagonal_matrix, IntegralLattice
import lib_rank17 as L
from isotropic_general import isotropic_subgroups_general

def build_target(kind):
    if kind == 'A1sq+':
        G = block_diagonal_matrix([L.cartan('A1'), L.cartan('A1')])
    elif kind == 'A1sq-':
        G = L.cartan('D6')
    else:
        raise ValueError(kind)
    Q = L.QuadModule(G)
    if kind == 'A1sq+':
        assert Q.N == 4 and Q.qdist == Counter({Fraction(0):1, Fraction(1,4):2, Fraction(1,2):1}), Q.qdist
    else:
        assert Q.N == 4 and Q.qdist == Counter({Fraction(0):1, Fraction(1,2):1, Fraction(3,4):2}), Q.qdist
    return Q

TARGET = build_target('A1sq+')

def enumerate_ADE_types_target(rank_target, maxdet, det_unit=4):
    comps = []
    for n in range(1, rank_target + 1):
        d = n + 1
        if d <= maxdet:
            comps.append((f'A{n}', n, d))
    for n in range(4, rank_target + 1):
        if 4 <= maxdet:
            comps.append((f'D{n}', n, 4))
    for name, rk, d in [('E6', 6, 3), ('E7', 7, 2), ('E8', 8, 1)]:
        if rk <= rank_target and d <= maxdet:
            comps.append((name, rk, d))
    results = []
    def rec(start, rem, cur, det):
        if rem == 0:
            if det % det_unit == 0:
                q = det // det_unit
                m = round(q ** 0.5)
                if m*m == q and det <= maxdet:
                    results.append((tuple(cur), det, m))
            return
        for i in range(start, len(comps)):
            name, rk, d = comps[i]
            if rk <= rem and det * d <= maxdet:
                rec(i, rem - rk, cur + [name], det * d)
    rec(0, rank_target, [], 1)
    results.sort(key=lambda x: (x[2], x[1], x[0]))
    return results

def has_order4(comps):
    cnt = Counter(comps)
    for name, mult in cnt.items():
        _, _, oi = L.component_info(name)
        if oi == 1:
            if mult >= 4: return True
        else:
            if mult >= 2: return True
    return False

def fullroot_root_count(comps, G, Q, H):
    if len(H) == 1:
        return L.roots_count_R(comps)
    R = IntegralLattice(G)
    gluing = [L.key_to_qq(Q.keys[h]) for h in H if h != 0]
    LL = R.overlattice(gluing)
    assert LL.determinant() == 4
    gm = LL.gram_matrix()
    assert all(gm[i,i] % 2 == 0 for i in range(gm.nrows()))
    assert gm.is_positive_definite()
    return len(LL.short_vectors(3)[2])

def analyze_type(comps, det, m, G, Q, full_HS, max_out=200000):
    n = G.nrows()
    gens = L.out_generators(comps)
    grp = L.generate_group(gens, n, limit=max_out)
    out_formula = L.out_order_formula(comps)
    assert len(grp) == out_formula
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
        assert len(addQ) == 4
        assert L.module_isometry_exists(addQ, qQ, TARGET.add, TARGET.q)
        sigmas = []
        invol_nontriv = []
        nontriv_orders = Counter()
        for pidx in S:
            mp = mp_list[pidx]
            sigma = tuple(coset_of[mp[reps[cid]]] for cid in range(4))
            for i in range(4):
                assert qQ[sigma[i]] == qQ[i]
                for j in range(4):
                    assert sigma[addQ[i][j]] == addQ[sigma[i]][sigma[j]]
            sigmas.append(sigma)
            if sigma != tuple(range(4)):
                o = L.perm_order(grp[pidx])
                nontriv_orders[o] += 1
                if o == 2:
                    invol_nontriv.append(pidx)
        image_order = len(set(sigmas))
        assert image_order in (1, 2)
        action_trivial = (image_order == 1)
        wR = L.weyl_order(comps)
        oL = wR * len(S)
        oSharp = oL // image_order
        rec = dict(comps=list(comps), det=det, m=m, n=n,
                   out_order=len(grp), stab=len(S), orbit_size=len(orbit),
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
    rank = int(sys.argv[1]) if len(sys.argv) > 1 else 18
    maxdet = int(sys.argv[2]) if len(sys.argv) > 2 else 256
    kinds = sys.argv[3] if len(sys.argv) > 3 else 'A1sq+'
    global TARGET
    for kind in kinds.split(','):
        TARGET = build_target(kind)
        print(f'=== rank {rank} ADE full-root search target {kind}, det=4m^2 <= {maxdet} ===')
        types = enumerate_ADE_types_target(rank, maxdet, 4)
        cands = [t for t in types if has_order4(t[0])]
        print('num_types', len(types), 'with_order4', len(cands), flush=True)
        all_orbs = []
        tot_iso = tot_quot = tot_full = 0
        for comps, det, m in cands:
            t1 = time.time()
            G = block_diagonal_matrix([L.cartan(c) for c in comps])
            Q = L.QuadModule(G)
            assert Q.N == det
            HS = isotropic_subgroups_general(Q, m)
            tot_iso += len(HS)
            quot = []
            for H in HS:
                addQ, qQ, reps, cosets, coset_of, Hperp = Q.quotient(H)
                if len(addQ) == 4 and L.module_isometry_exists(addQ, qQ, TARGET.add, TARGET.q):
                    quot.append(H)
            tot_quot += len(quot)
            full = []
            for H in quot:
                rc = fullroot_root_count(comps, G, Q, H)
                if rc == L.roots_count_R(comps):
                    full.append(H)
            tot_full += len(full)
            if full:
                orbs = analyze_type(comps, det, m, G, Q, full)
                all_orbs.extend(orbs)
                for o in orbs:
                    print(' TYPE', comps, 'det', det, 'm', m, '|Out|', o['out_order'],
                          'orbit', o['orbit_size'], 'Stab', o['stab'], 'img', o['image_order'],
                          'invol_nontriv', o['invol_nontriv'], 'orders', o['nontriv_orders'],
                          'split', o['split'], 'non_surj', o['non_surj'], 'roots', o['roots'],
                          't=%.2f'%(time.time()-t1), flush=True)
            else:
                print(' TYPE', comps, 'det', det, 'm', m, 'iso', len(HS), 'quot', len(quot), 'full 0',
                      't=%.2f'%(time.time()-t1), flush=True)
        print('=== SUMMARY ===')
        print('all_orbit_classes', len(all_orbs))
        print('split', sum(1 for o in all_orbs if o['split']))
        print('non_surj', sum(1 for o in all_orbs if o['non_surj']))
        sns = [o for o in all_orbs if not o['split'] and not o['non_surj']]
        print('surjective_nonsplit', len(sns))
        for o in sns:
            print('SURJ_NONSPLIT', o)
        print('time_seconds %.2f' % (time.time()-t0))

if True:
    main()
