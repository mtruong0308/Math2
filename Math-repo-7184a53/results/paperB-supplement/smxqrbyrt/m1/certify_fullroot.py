"""
Independent exact certification of all 14 rank-17 full-root ADE gluing orbits
found by search_rank17.py.  Reads search_rank17.json (R multiset + glue vectors),
rebuilds every lattice L, checks every assertion, and writes explicit
Gram/basis matrices and section/stabilizer matrices.
"""
import json, sys
from fractions import Fraction
from collections import Counter
from sage.all import block_diagonal_matrix, IntegralLattice, matrix, ZZ, QQ, vector
import lib_rank17 as L

def parse_glue_key(g):
    return tuple(Fraction(x) % 1 for x in g)

def gram_of(comps):
    return block_diagonal_matrix([L.cartan(c) for c in comps])

def key_to_idx(Q, key):
    key = tuple(Fraction(x) % 1 for x in key)
    return Q.key_to_idx[key]

def subgroup_from_vectors(Q, vecs):
    H = {0}
    # closure under addition of zero plus generators
    gens = [key_to_idx(Q, v) for v in vecs]
    frontier = list(H)
    while frontier:
        x = frontier.pop()
        for g in gens:
            y = Q.add[x][g]
            if y not in H:
                H.add(y)
                frontier.append(y)
    return frozenset(H)

def matrix_to_int_lines(M):
    lines = []
    for i in range(M.nrows()):
        lines.append(' '.join(str(M[i,j]) for j in range(M.ncols())))
    return lines

def matrix_to_qq_lines(M):
    lines = []
    for i in range(M.nrows()):
        row = []
        for j in range(M.ncols()):
            x = M[i,j]
            row.append(str(x))
        lines.append(' '.join(row))
    return lines

def perm_to_matrix(n, perm):
    P = matrix(ZZ, n, n, 0)
    for j in range(n):
        P[perm[j], j] = 1
    return P

def induced_sigma(Q, H, reps, coset_of, Hperp, mp):
    sigma = []
    for cid in range(len(reps)):
        x = reps[cid]
        y = mp[x]
        assert y in Hperp
        sigma.append(coset_of[y])
    return tuple(sigma)

def main():
    data = json.load(open('search_rank17.json'))
    orbits = data['orbits']
    out = []
    gram_out = []
    sec_out = []
    nonsurj_out = []
    out.append('=== Independent exact certification of rank-17 full-root orbits ===')
    out.append(f'Number of orbits in search_rank17.json: {len(orbits)}')
    assert len(orbits) == 14
    counts = Counter()
    for o in orbits:
        idx = o['orbit_index']
        comps = tuple(o['comps'])
        det = o['det']; m = o['m']
        G = gram_of(comps)
        n = G.nrows()
        assert n == 17
        assert G.is_symmetric() and G.is_positive_definite()
        assert all(G[i,i] % 2 == 0 for i in range(n))
        assert int(G.det()) == det
        Q = L.QuadModule(G)
        # Rebuild glue subgroup H from stored glue vectors
        vecs = [parse_glue_key(g) for g in o['glue_keys'] if any(Fraction(x) != 0 for x in g)]
        if m == 1:
            assert len(vecs) == 0
            H = frozenset([0])
        else:
            H = subgroup_from_vectors(Q, vecs)
        assert len(H) == m, (idx, len(H), m)
        assert Q.is_isotropic_subgroup(H), (idx, 'H not isotropic')
        # check stored H indices match
        assert set(H) == set(o['H']), (idx, 'H mismatch')
        # Construct L and basis / Gram matrix
        R = IntegralLattice(G)
        rc = L.roots_count_R(comps)
        assert len(R.short_vectors(3)[2]) == rc, (idx, 'root count formula mismatch')
        if m == 1:
            LL = R
        else:
            gluing = [L.key_to_qq(Q.keys[h]) for h in sorted(H) if h != 0]
            LL = R.overlattice(gluing)
        assert LL.rank() == 17
        assert int(LL.determinant()) == 8, (idx, LL.determinant())
        GL = LL.gram_matrix()
        assert GL.is_symmetric() and GL.is_positive_definite()
        assert all(GL[i,i] % 2 == 0 for i in range(17))
        B = LL.basis_matrix()
        assert B.nrows() == 17 and B.ncols() == 17
        # Basis matrix rows are vectors in simple-root coordinates: B G B^T = G_L
        assert B * G * B.transpose() == GL, (idx, 'basis Gram relation failed')
        roots = len(LL.short_vectors(3)[2])
        assert roots == rc == o['roots'], (idx, roots, rc, o['roots'])
        # Direct discriminant form of L
        QL = L.QuadModule(GL)
        assert QL.N == 8
        assert QL.invariants == (2, 2, 2), (idx, QL.invariants)
        assert QL.qdist == L.TARGET_Q.qdist, (idx, QL.qdist)
        assert L.module_isometry_exists(QL.add, QL.q, L.TARGET_Q.add, L.TARGET_Q.q), (idx, 'A_L not Delta31')
        # Recompute Out(R), stabilizer and induced quotient action
        gens = L.out_generators(comps)
        for p in gens:
            assert L.verify_perm_isometry(G, p)
        grp = L.generate_group(gens, n, limit=10000)
        assert len(grp) == L.out_order_formula(comps) == o['out_order']
        mp_list = [Q.perm_on_module(p) for p in grp]
        # verify orbit and stabilizer
        orbit = {frozenset(mp[h] for h in H) for mp in mp_list}
        assert len(orbit) == o['orbit_size'], (idx, len(orbit), o['orbit_size'])
        S = [pidx for pidx, mp in enumerate(mp_list)
             if frozenset(mp[h] for h in H) == H]
        assert len(S) == o['stab'], (idx, len(S), o['stab'])
        assert len(orbit) * len(S) == len(grp)
        addQ, qQ, reps, cosets, coset_of, Hperp = Q.quotient(H)
        assert L.module_isometry_exists(addQ, qQ, L.TARGET_Q.add, L.TARGET_Q.q)
        sigmas = []
        nontriv_invol = []
        nontriv_others = []
        for pidx in S:
            mp = mp_list[pidx]
            sig = induced_sigma(Q, H, reps, coset_of, Hperp, mp)
            assert sorted(sig) == list(range(8))
            for i in range(8):
                assert qQ[sig[i]] == qQ[i]
            # full addition preserving check
            for i in range(8):
                for j in range(8):
                    assert sig[addQ[i][j]] == addQ[sig[i]][sig[j]]
            sigmas.append(sig)
            if sig != tuple(range(8)):
                if L.perm_order(grp[pidx]) == 2:
                    nontriv_invol.append(pidx)
                else:
                    nontriv_others.append(pidx)
        image_order = len(set(sigmas))
        assert image_order == o['image_order'], (idx, image_order, o['image_order'])
        assert image_order in (1, 2)
        assert len(nontriv_invol) == o['invol_nontriv'], (idx, len(nontriv_invol), o['invol_nontriv'])
        action_trivial = (image_order == 1)
        assert action_trivial == o['action_trivial']
        # Verify |O(L)| and |O#(L)| from structural criterion
        wR = L.weyl_order(comps)
        assert wR == o['wR']
        assert wR * len(S) == o['oL']
        assert o['oL'] // image_order == o['oSharp']
        # Record basis and Gram matrices
        gram_out.append(f'### ORBIT {idx}: R={list(comps)} detR={det} m={m} #roots={roots}')
        gram_out.append('# glue vectors in simple-root coordinates (mod Z):')
        for h in sorted(H):
            if h != 0:
                gram_out.append('glue ' + ' '.join(str(Q.keys[h][k]) for k in range(n)))
        gram_out.append('# basis matrix B (rows are L-basis vectors in R simple-root coordinates):')
        gram_out.extend(matrix_to_qq_lines(B))
        gram_out.append('# Gram matrix G_L = B G_R B^T:')
        gram_out.extend(matrix_to_int_lines(GL))
        gram_out.append('')
        # Section / stabilizer
        sec_out.append(f'### ORBIT {idx}: R={list(comps)} m={m} |Out|={len(grp)} |Stab|={len(S)} image={image_order} split={o["split"]} non_surj={o["non_surj"]}')
        if o['split']:
            assert len(nontriv_invol) >= 1
            pidx = nontriv_invol[0]
            P = perm_to_matrix(n, grp[pidx])
            assert P * P == identity_matrix_ZZ(n)
            assert P.transpose() * G * P == G
            # verify P stabilizes H: induced map on A_R sends H to H
            mp = mp_list[pidx]
            assert frozenset(mp[h] for h in H) == H
            sig = induced_sigma(Q, H, reps, coset_of, Hperp, mp)
            assert sig != tuple(range(8))
            sec_out.append('# involution section permutation (e_j -> e_{perm[j]}): ' + str(list(grp[pidx])))
            sec_out.append('# involution section matrix P:')
            sec_out.extend(matrix_to_int_lines(P))
        elif o['non_surj']:
            if len(S) == 1:
                assert len(nontriv_invol) == 0
                sec_out.append('# trivial stabilizer: no nonidentity stabilizer element; pi=1, O#(L)=O(L)=W(R)')
            else:
                # stabilizer nontrivial but acts trivially on A_L
                assert action_trivial
                nonid = [pidx for pidx in S if grp[pidx] != tuple(range(n))]
                assert len(nonid) == len(S) - 1
                pidx = nonid[0]
                P = perm_to_matrix(n, grp[pidx])
                assert P * P == identity_matrix_ZZ(n)
                assert P.transpose() * G * P == G
                mp = mp_list[pidx]
                assert frozenset(mp[h] for h in H) == H
                sig = induced_sigma(Q, H, reps, coset_of, Hperp, mp)
                assert sig == tuple(range(8))
                sec_out.append('# nontrivial stabilizer element acts trivially on A_L (pi=1): perm=' + str(list(grp[pidx])))
                sec_out.append('# stabilizer matrix P:')
                sec_out.extend(matrix_to_int_lines(P))
        sec_out.append('')
        # Detailed exceptional record
        if o['non_surj']:
            nonsurj_out.append(f'=== NON-SURJECTIVE ORBIT {idx} ===')
            nonsurj_out.append(f'R = {list(comps)}, rank=17, det(R)={det}, m=[L:R]={m}')
            nonsurj_out.append(f'|Out(R)|={len(grp)}, |Stab_Out(H)|={len(S)}, |image pi|={image_order}')
            nonsurj_out.append(f'#roots(L)={roots} (= #roots(R), so R(L)=R)')
            nonsurj_out.append(f'|W(R)|={wR}, |O(L)|={o["oL"]}, |O_#(L)|={o["oSharp"]}')
            for h in sorted(H):
                if h != 0:
                    nonsurj_out.append('glue h = (' + ','.join(str(Q.keys[h][k]) for k in range(n)) + ')')
            nonsurj_out.append('Basis matrix B of L in R simple-root coordinates:')
            nonsurj_out.extend(matrix_to_qq_lines(B))
            nonsurj_out.append('Gram matrix G_L:')
            nonsurj_out.extend(matrix_to_int_lines(GL))
            if len(S) > 1:
                pidx = [pidx for pidx in S if grp[pidx] != tuple(range(n))][0]
                P = perm_to_matrix(n, grp[pidx])
                nonsurj_out.append('Nontrivial stabilizer permutation: ' + str(list(grp[pidx])))
                nonsurj_out.append('Nontrivial stabilizer matrix P (acts trivially on A_L):')
                nonsurj_out.extend(matrix_to_int_lines(P))
            nonsurj_out.append('')
        counts[(o['image_order'], o['split'], o['stab'] > 1)] += 1
        out.append(f'ORBIT {idx}: R={list(comps)} detR={det} m={m} roots={roots} '
                   f'|Out|={len(grp)} orbit={len(orbit)} |Stab|={len(S)} img={image_order} '
                   f'invol_nontriv={len(nontriv_invol)} split={o["split"]} non_surj={o["non_surj"]} ... OK')
    # summary assertions
    assert sum(1 for o in orbits if o['non_surj']) == 3
    assert sum(1 for o in orbits if o['split']) == 11
    assert sum(1 for o in orbits if o['image_order'] == 2 and not o['split']) == 0
    assert sum(1 for o in orbits if o['stab'] == 1) == 2
    assert sum(1 for o in orbits if o['action_trivial'] and o['stab'] > 1) == 1
    out.append('=== SUMMARY ===')
    out.append('orbits=14, non_surjective=3 (2 trivial stabilizer, 1 trivial action with |Stab|=2), surjective_split=11, surjective_nonsplit=0')
    out.append('ALL CHECKS PASSED')
    open('gram_matrices_fullroot.txt','w').write('\n'.join(gram_out) + '\n')
    open('sections_fullroot.txt','w').write('\n'.join(sec_out) + '\n')
    open('non_surjective_examples.txt','w').write('\n'.join(nonsurj_out) + '\n')
    print('\n'.join(out))
    print('Wrote gram_matrices_fullroot.txt, sections_fullroot.txt, non_surjective_examples.txt')

def identity_matrix_ZZ(n):
    M = matrix(ZZ, n, n, 0)
    for i in range(n):
        M[i,i] = 1
    return M

if __name__ == '__main__':
    main()
