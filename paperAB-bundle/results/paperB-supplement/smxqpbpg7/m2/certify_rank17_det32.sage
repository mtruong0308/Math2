# Exhaustive rank-17, determinant-32 ADE glue search.
# For every rank-17 ADE root lattice R with det R = 32 = 8*2^2 (13 without E8
# and 4 with an E8 factor), enumerate all isotropic order-2 glue classes H < A_R
# with H^perp/H = Delta_3^1, check whether the overlattice L has full root
# system R, group glue classes into Out(R)-orbits, and compute Stab_{Out(R)}(H)
# and its action on A_L.  Exact arithmetic.
# Run: sage certify_rank17_det32.sage
from sage.all import *
from collections import Counter
exec(open('lattice_lib.sage').read())

# Enumerate all multisets of rank-17 ADE types with determinant 32.
blocks = []
for n in range(1, 18):
    blocks.append(('A%d' % n, n, n+1))
for n in range(4, 18):
    blocks.append(('D%d' % n, n, 4))
blocks += [('E6', 6, 3), ('E7', 7, 2), ('E8', 8, 1)]

def gen_compositions(rank, start, cur, out):
    if rank == 0:
        out.append(tuple(cur)); return
    for i in range(start, len(blocks)):
        name, r, d = blocks[i]
        if r <= rank:
            gen_compositions(rank-r, i, cur+[i], out)

comps = []
gen_compositions(17, 0, [], comps)
det32 = sorted(set(tuple(sorted(blocks[i][0] for i in inds))
                   for inds in comps
                   if __import__('math').prod(blocks[i][2] for i in inds) == 32))
print('rank-17 ADE root systems of det 32:', len(det32),
      '(without E8:', sum(1 for t in det32 if 'E8' not in t), ')')

full_classes = []
for types in det32:
    C = block_diag([cartan_type(t) for t in types])
    r = 17
    A = discr_elements(C)
    assert len(A) == 32
    idx = {x: i for i, x in enumerate(A)}
    zero = tuple(QQ(0) for _ in range(r))
    zi = idx[zero]
    perms = graph_automorphisms(C)
    # isotropic elements of order dividing 2
    hs = []
    for x in A:
        if x == zero:
            continue
        xv = vector(QQ, list(x))
        if all((2*xv[i]).denominator() == 1 for i in range(r)) and qval(C, x) == 0:
            hs.append(x)
    # orbits of H=<h> under Out(R)
    seen = set(); orbits = []
    for h in hs:
        if h in seen:
            continue
        orb = set(act_A(C, h, p) for p in perms)
        orbits.append((h, orb)); seen |= orb
    exp_roots = roots_in_R(types)
    W = W_order([t for t in types if t[0] != 'E' or len(t) == 2])
    # W_order accepts 'E6','E7','E8' as strings too
    W = W_order(list(types))
    for h, orb in orbits:
        H = subgroup([h], C)
        assert len(H) == 2
        Hperp, reps = quotient_reps(A, C, H)
        qd = q_distribution(C, reps)
        isD1 = (qd == TARGET_D1)
        isD2 = (qd == TARGET_D2)
        if not isD1:
            continue
        stab = stabilizer_of_H(C, H, perms)
        assert len(stab) == len(perms)//len(orb)
        acts = action_on_quotient(C, H, reps, stab)
        nontriv = any(a != tuple(range(8)) for a in acts)
        inv_nontriv = any(perm_order(p) == 2 and a != tuple(range(8))
                          for p, a in zip(stab, acts))
        G = make_L_gram(C, [h])
        nr = len(QuadraticForm(ZZ, G).short_vector_list_up_to_length(2)[1])
        if nr != exp_roots:
            continue
        rec = dict(types=list(types), h=[str(x) for x in h], orbit_size=len(orb),
                   stab=len(stab), surjective=bool(nontriv),
                   involution_nontrivial=bool(inv_nontriv),
                   roots=int(nr), W=int(W), aut=str(W*len(stab)),
                   G=[[int(x) for x in row] for row in G.rows()])
        full_classes.append(rec)
        print('FULL CLASS: types=%s roots=%d orbit=%d |Stab|=%d pi_nontrivial=%s '
              'involution_nontrivial=%s |O|=%s h=%s' %
              (types, nr, len(orb), len(stab), nontriv, inv_nontriv, W*len(stab),
               tuple(str(x) for x in h)))

# Summary assertions
n_nonsurj = sum(1 for c in full_classes if not c['surjective'])
n_split = sum(1 for c in full_classes if c['surjective'] and c['involution_nontrivial'])
n_surj_nonsplit = sum(1 for c in full_classes if c['surjective'] and not c['involution_nontrivial'])
print('SUMMARY det-32 rank-17 full-root classes:', len(full_classes))
print('  non-surjective (pi trivial):', n_nonsurj)
print('  split surjective:', n_split)
print('  surjective non-split:', n_surj_nonsplit)
assert len(full_classes) == 8
assert n_nonsurj == 3
assert n_split == 5
assert n_surj_nonsplit == 0
# Confirm E8-containing det32 root systems produce no full-root classes
assert all('E8' not in c['types'] for c in full_classes)
print('All det-32 rank-17 root systems with an E8 factor have no full-root overlattice;')
print('such a lattice would be L_9 + E8 with rank-9 Delta_3^1, and both rank-9 classes split.')

with open('rank17_det32_classes.txt', 'w') as f:
    f.write('Exhaustive rank-17 det-32 full-root ADE glue classes (A_L = Delta_3^1)\n')
    f.write('8 classes: 3 non-surjective, 5 split, 0 surjective non-split\n\n')
    for i, c in enumerate(full_classes):
        f.write('=== class %d: %s ===\n' % (i, c['types']))
        f.write('roots=%d |Stab|=%d pi_nontrivial=%s involution_nontrivial=%s |O|=%s\n' %
                (c['roots'], c['stab'], c['surjective'], c['involution_nontrivial'], c['aut']))
        f.write('glue h = (%s)\n' % ','.join(c['h']))
        f.write('Gram matrix:\n')
        for row in c['G']:
            f.write('[' + ' '.join('%3d' % int(x) for x in row) + ']\n')
        f.write('\n')
print('wrote rank17_det32_classes.txt')
print('DET32 RANK17 SEARCH PASSED')
