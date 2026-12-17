# Bounded search for surjective non-split rank-17 full-root classes.
#
# A surjective non-split extension needs K = Stab_{Out(R)}(H) to have an
# element of order 4 (if all elements of K had order <= 2, any nonzero
# homomorphism K -> Aut(A_L) = C2 would be nonzero on an involution).
#
# Out(R) = prod_F (Out(F) wr S_{c_F}) over isomorphism types F of irreducible
# ADE factors.  Out(F) is trivial, C2, or S3 (for D4); its exponent divides 6
# and it has no element of order 4.  An element of order 4 in Out(F) wr S_c
# exists iff:
#   * c >= 4 (a 4-cycle in S_c), or
#   * c >= 2 and Out(F) != 1: take (a,1,...,1)*sigma with a^2=1, a != 1 and
#     sigma a transposition; its square is (a,a,1,...,1) != 1, so order 4
#     (C2 wr S2 = D8).  This includes c=2,3 for A_n (n>=2), D_n (n>=5),
#     D4 and E6.
# No other combination gives order 4: a direct product of groups of exponent
# dividing 6 has exponent dividing 6.
#
# This script exhaustively checks all rank-17 E8-free ADE root systems R with
# det R = 8*m^2 <= 800 satisfying this necessary order-4 condition, over all
# totally isotropic subgroups H <= A_R of order m with H^perp/H = Delta_3^1,
# and checks whether the overlattice L has full root system R.  For every
# full-root H it computes the Out(R)-orbit, the stabilizer and the action on
# A_L, hence decides non-surjective / split / surjective non-split.  (E8-containing
# rank-17 full-root lattices cannot have det > 8: deleting E8 gives a rank-9
# even lattice of det 8 and Delta_3^1, and the rank-9 classification in
# synthesis §23 has only det-8 root systems A1^2+E7 and A1+D8.)
#
# Run: sage search_order4_bounds.sage
from sage.all import *
from collections import Counter
import math, time, json
exec(open('lattice_lib.sage').read())

blocks = []
for n in range(1, 18):
    blocks.append(('A%d' % n, n, n+1))
for n in range(4, 18):
    blocks.append(('D%d' % n, n, 4))
blocks += [('E6', 6, 3), ('E7', 7, 2)]  # E8-free search

def gen_compositions(rank, start, cur, out):
    if rank == 0:
        out.append(tuple(cur)); return
    for i in range(start, len(blocks)):
        name, r, d = blocks[i]
        if r <= rank:
            gen_compositions(rank-r, i, cur+[i], out)

def out_factor_order(t):
    if t[0] == 'A':
        return 1 if int(t[1:]) == 1 else 2
    if t[0] == 'D':
        return 6 if int(t[1:]) == 4 else 2
    if t == 'E6':
        return 2
    return 1  # E7, E8

def has_order4(types):
    cnt = Counter(types)
    for t, c in cnt.items():
        if c >= 4:
            return True
        if c >= 2 and out_factor_order(t) > 1:
            return True
    return False

comps = []
gen_compositions(17, 0, [], comps)
cands = []
for inds in comps:
    types = tuple(sorted(blocks[i][0] for i in inds))
    det = 1
    for i in inds:
        det *= blocks[i][2]
    if det % 8:
        continue
    q = det // 8; m = math.isqrt(q)
    if m*m != q or det > 800:
        continue
    if has_order4(types):
        cands.append((types, det, m))
cands = sorted(set(cands))
print('rank-17 E8-free candidates det<=800 with an order-4 element in Out(R):', len(cands), flush=True)
print('by det:', sorted(Counter(d for _, d, _ in cands).items()), flush=True)
assert len(cands) == 65
t0 = time.time()
summary = []
full_root_orbits = []

def closure_set(H, x, add):
    S = set(H); S.add(x); changed = True
    while changed:
        changed = False
        for a in list(S):
            for b in list(S):
                c = add[a][b]
                if c not in S:
                    S.add(c); changed = True
    return frozenset(S)

for ci, (types, det, m) in enumerate(cands):
    C = block_diag([cartan_type(t) for t in types]); r = 17
    A = discr_elements(C); nA = len(A)
    assert nA == det
    idx = {x: i for i, x in enumerate(A)}
    zero = tuple(QQ(0) for _ in range(r)); zi = idx[zero]
    add = [[0]*nA for _ in range(nA)]
    for i, x in enumerate(A):
        row = add[i]
        for j, y in enumerate(A):
            row[j] = idx[add_mod1(x, y)]
    qs = [qval(C, x) for x in A]
    isotropic = [q == 0 for q in qs]
    bint = [[((qs[add[i][j]] - qs[i] - qs[j]) in ZZ) for j in range(nA)] for i in range(nA)]
    all_sub = {frozenset([zi])}; frontier = [frozenset([zi])]; Hlist = []
    while frontier:
        newf = []
        for H in frontier:
            if len(H) == m:
                Hlist.append(H); continue
            if m % len(H) != 0:
                continue
            Hl = list(H)
            for x in range(nA):
                if x in H or not isotropic[x]:
                    continue
                if not all(bint[x][h] for h in Hl):
                    continue
                H2 = closure_set(Hl, x, add); l2 = len(H2)
                if l2 > m or m % l2 != 0:
                    continue
                if H2 not in all_sub:
                    all_sub.add(H2); newf.append(H2)
        frontier = newf
    target = Counter({QQ(0): 3, QQ(1)/4: 3, QQ(1)/2: 1, QQ(3)/4: 1})
    nquot = 0
    fulls = []
    exp = roots_in_R(types)
    for H in Hlist:
        Hl = sorted(H)
        Hperp = [x for x in range(nA) if all(bint[x][h] for h in Hl)]
        if len(Hperp) != 8*m:
            continue
        seen = set(); reps = []
        for x in Hperp:
            if x in seen:
                continue
            reps.append(x)
            for h in Hl:
                seen.add(add[x][h])
        if len(reps) != 8:
            continue
        if Counter(qs[x] for x in reps) != target:
            continue
        nquot += 1
        gens = []; cur = {zi}
        for x in sorted(H):
            if x not in cur:
                gens.append(x)
                cur = set(closure_set(cur, x, add))
                if len(cur) == len(H):
                    break
        D = lcm([x.denominator() for g in gens for x in A[g]])
        rows = [[D if i == j else 0 for j in range(r)] for i in range(r)]
        for g in gens:
            rows.append([int(D*A[g][i]) for i in range(r)])
        Hmat = matrix(ZZ, rows).hermite_form(include_zero_rows=False)
        P = matrix(QQ, Hmat) / D
        G = matrix(ZZ, P * C * P.transpose())
        nr = len(QuadraticForm(ZZ, G).short_vector_list_up_to_length(2)[1])
        if nr == exp:
            fulls.append((H, Hperp, reps))
    # Classify full-root H's by Out(R)-orbit
    orbits_here = []
    if fulls:
        perms = graph_automorphisms(C)
        def act_H(H, p):
            P = perm_to_matrix(p)
            return frozenset(idx[vec_mod1(vector(QQ, list(A[x])) * P)] for x in H)
        seen_full = set()
        for H, Hperp, reps in fulls:
            if H in seen_full:
                continue
            orb = {act_H(H, p) for p in perms}
            seen_full |= orb
            stab = [p for p in perms if act_H(H, p) == H]
            def cidx(x):
                for i, rep in enumerate(reps):
                    if add[x][idx[neg_mod1(A[rep])]] in H:
                        return i
                raise RuntimeError
            acts = []
            for p in stab:
                P = perm_to_matrix(p)
                acts.append(tuple(cidx(idx[vec_mod1(vector(QQ, list(A[x])) * P)]) for x in reps))
            nontriv = any(a != tuple(range(8)) for a in acts)
            inv_nontriv = any(perm_order(p) == 2 and a != tuple(range(8))
                              for p, a in zip(stab, acts))
            kind = ('non-surjective' if not nontriv else
                    ('split' if inv_nontriv else 'SURJECTIVE-NON-SPLIT'))
            rec = dict(types=list(types), det=int(det), roots=int(exp),
                       orbit_size=len(orb), stab=len(stab),
                       surjective=bool(nontriv), involution_nontrivial=bool(inv_nontriv),
                       kind=kind)
            orbits_here.append(rec); full_root_orbits.append(rec)
            print('  FULL-ROOT CLASS: types=%s roots=%d orbit=%d |Stab|=%d kind=%s' %
                  (types, exp, len(orb), len(stab), kind), flush=True)
            assert kind != 'SURJECTIVE-NON-SPLIT'
    summary.append(dict(types=list(types), det=int(det), m=int(m),
                        nH=int(len(Hlist)), nquot=int(nquot),
                        nfull=int(len(fulls)), full_orbits=orbits_here))
    print('[%2d/%2d] R=%-58s det=%3d m=%2d |H|=%5d quotD1=%5d fullRootH=%2d orbits=%d elapsed=%.1f' %
          (ci+1, len(cands), str(types), det, m, len(Hlist), nquot, len(fulls),
           len(orbits_here), time.time()-t0), flush=True)

print('SUMMARY candidates=%d full-root H total=%d full-root Out-orbits=%d elapsed=%.1f' %
      (len(summary), sum(s['nfull'] for s in summary), len(full_root_orbits), time.time()-t0))
print('Full-root classes found in this bounded search:')
for rec in full_root_orbits:
    print('  ', rec)
assert len(summary) == 65
assert len(full_root_orbits) == 2, full_root_orbits
assert {tuple(r['types']) for r in full_root_orbits} == {('A1', 'D4', 'D6', 'D6'), ('A1', 'D8', 'D8')}
assert all(r['kind'] != 'SURJECTIVE-NON-SPLIT' for r in full_root_orbits)
print('CONCLUSION: among all 65 rank-17 E8-free ADE root systems with det=8m^2<=800')
print('and an order-4 element in Out(R), the only full-root classes with quotient Delta_3^1')
print('are A1+D4+D6+D6 (split with involution) and A1+D8+D8 (non-surjective, Stab=C2')
print('acting trivially).  No surjective non-split full-root class occurs in this range.')
json.dump(summary, open('search_order4_bounds_summary.json', 'w'), indent=1)
