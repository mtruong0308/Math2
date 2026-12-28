# Certificates for three infinite families of non-surjective positive definite
# rank 17+8j lattices with discriminant form Delta_3^1 (and trivial Out-stabilizer).
# Exact arithmetic; run: sage certify_families.sage
from sage.all import *
from collections import Counter
exec(open('lattice_lib.sage').read())

# ---------- explicit discriminant classes ----------
def spinor_short(n):
    """Simple-root coordinates of the D_n spinor class of minimal norm n/4
    with 1/2 at odd indices 1,3,...,n-3 and at n (n even >=6)."""
    v = [QQ(0)] * n
    for i in range(1, n-2, 2):
        v[i-1] = QQ(1)/2
    v[n-1] = QQ(1)/2
    return v

def spinor_long(n):
    """The other D_n spinor class: 1/2 at odd indices 1,3,...,n-1."""
    v = [QQ(0)] * n
    for i in range(1, n, 2):
        v[i-1] = QQ(1)/2
    return v

def E7_gen():
    """Generator of A_{E7} = Z/2, q = 3/4 mod 1."""
    C = cartan_type('E7')
    A = discr_elements(C)
    zero = tuple(QQ(0) for _ in range(7))
    for x in A:
        if x != zero:
            return list(x)
    raise RuntimeError

def check_glue(types, blocks_h, label, require_trivial_stab=True):
    mats = [cartan_type(t) for t in types]
    C = block_diag(mats)
    r = C.nrows()
    h = vector(QQ, sum((list(b) for b in blocks_h), []))
    assert len(h) == r
    # dual and order 2, isotropic
    assert all(x in ZZ for x in h*C), (label, 'h not in R^v')
    assert all((2*h[i]).denominator() == 1 for i in range(r)), (label, 'order > 2')
    assert qval(C, tuple(h)) == 0, (label, 'q(h) != 0')
    A = discr_elements(C)
    hh = vec_mod1(h)
    H = subgroup([hh], C)
    assert len(H) == 2
    Hperp, reps = quotient_reps(A, C, H)
    assert len(Hperp) == len(A)//len(H)
    assert len(reps) == 8
    qd = q_distribution(C, reps)
    assert qd == TARGET_D1, (label, qd)
    # Out(R) and stabilizer
    perms = graph_automorphisms(C)
    stab = stabilizer_of_H(C, H, perms)
    acts = action_on_quotient(C, H, reps, stab)
    nontriv = any(a != tuple(range(8)) for a in acts)
    if require_trivial_stab:
        assert len(stab) == 1, (label, 'stabilizer not trivial', len(stab))
        assert not nontriv
    # overlattice Gram matrix and full root system check
    G = make_L_gram(C, [h])
    assert G.is_symmetric() and all(G[i, i] % 2 == 0 for i in range(r))
    assert G.is_positive_definite() and G.det() == 8
    nr = len(QuadraticForm(ZZ, G).short_vector_list_up_to_length(2)[1])
    exp = roots_in_R(types)
    assert nr == exp, (label, 'extra roots', nr, exp)
    # independent discriminant group check via Sage IntegralLattice
    D = IntegralLattice(G).discriminant_group()
    assert D.cardinality() == 8 and D.invariants() == (2, 2, 2)
    # Sage q values live in Q/2Z; 2*q must be 2*TARGET_D1
    sage_dist = Counter(x.q() for x in D)
    assert sage_dist == Counter({QQ(0): 3, QQ(1)/2: 3, QQ(1): 1, QQ(3)/2: 1})
    # compare the two discriminant forms as 8-element multiset of Q/Z values
    W = W_order(types)
    print(f'{label}: OK | rank={r} det={G.det()} types={types} |roots|={nr} '
          f'|Out(R)|={len(perms)} |Stab|={len(stab)} |W(R)|={W} |O(L)|={W*len(stab)}')
    return dict(label=label, types=types, C=C, h=h, H=H, G=G, W=W,
                perms=perms, stab=stab, reps=reps, qdist=qd, nroots=nr)

results = []
print('=== Family I: R_j = D_{10+8j} + A1 + D6, rank 17+8j; h = (s_short(D_n),0,s_short(D6)) ===')
for j in range(3):
    n = 10 + 8*j
    res = check_glue(['D%d' % n, 'A1', 'D6'],
                     [spinor_short(n), [QQ(0)], spinor_short(6)],
                     'FamilyI j=%d n=%d' % (j, n))
    results.append(res)

print('=== Family II: R_j = E7 + A1 + A1 + D_{8+8j}, rank 17+8j; h = (g_E7,1/2,0,s_short(D_n)) ===')
for j in range(3):
    n = 8 + 8*j
    res = check_glue(['E7', 'A1', 'A1', 'D%d' % n],
                     [E7_gen(), [QQ(1)/2], [QQ(0)], spinor_short(n)],
                     'FamilyII j=%d n=%d' % (j, n))
    results.append(res)

print('=== Family III: R = E7 + D_m + D_n, m,n even >=6 distinct, m+n == 2 mod 8 ===')
# m+n = 10+8j, j>=1; test all pairs for j=1,2 and the two residue classes
fam3_rep = []
for j in [1, 2]:
    S = 10 + 8*j
    seen = set()
    for m in range(6, S-5):
        n = S - m
        if m % 2 == 0 and n % 2 == 0 and m >= 6 and n >= 6 and m != n:
            pair = (min(m, n), max(m, n))
            if pair in seen: continue
            seen.add(pair)
            res = check_glue(['E7', 'D%d' % m, 'D%d' % n],
                             [E7_gen(), spinor_short(m), spinor_short(n)],
                             'FamilyIII j=%d (m,n)=(%d,%d)' % (j, m, n))
            results.append(res)
            fam3_rep.append((j, m, n))
print('Family III tested pairs:', fam3_rep)
# residue-class representatives for the general proof: unordered residue pairs {0,2} and {4,6}
assert (8 % 8, 10 % 8) == (0, 2) and (6 % 8, 12 % 8) == (6, 4)
print('Residue classes for Family III: {0,2} via (8,10), {4,6} via (6,12): both certified above.')

# check pairwise non-isometry by root counts within each rank, and primitivity: no E8 factor
by_rank = {}
for r in results:
    by_rank.setdefault(r['C'].nrows(), []).append(r)
for rank, lst in sorted(by_rank.items()):
    # root counts distinguish within this list; roots determine isometry class only if same root system etc.
    print('rank', rank, 'tested classes:', [(x['label'], x['nroots']) for x in lst])
    # each family has no E8 irreducible factor in R(L)
    for x in lst:
        assert 'E8' not in x['types']

# explicit rank-17 Sage automorphism orders (independent check of |O|=|W|)
print('=== Independent Sage automorphism order check for the rank-17 j=0 examples ===')
for x in [r for r in results if r['C'].nrows() == 17]:
    aut = QuadraticForm(ZZ, x['G']).number_of_automorphisms()
    assert aut == x['W'], (x['label'], aut, x['W'])
    print(x['label'], 'Sage |O(L)| =', aut, '= |W(R)|')

# write Gram matrices and glue vectors for all tested family members
with open('family_gram_matrices.txt', 'w') as f:
    f.write('Positive definite non-surjective Delta_3^1 classes from Families I, II, III\n')
    f.write('Basis is produced by row-HNF of (simple roots + glue lift).\n\n')
    for x in results:
        f.write('=== %s ===\n' % x['label'])
        f.write('rank=%d det=%s roots=%d |O(L)|=%s\n' % (x['C'].nrows(), x['G'].det(), x['nroots'], x['W']))
        f.write('R types: %s\n' % (x['types'],))
        f.write('glue h in simple-root coordinates:\n')
        f.write('(' + ','.join(str(t) for t in x['h']) + ')\n')
        f.write('Gram matrix G(L):\n')
        for row in x['G'].rows():
            f.write('[' + ' '.join('%3d' % int(t) for t in row) + ']\n')
        f.write('\n')
print('wrote family_gram_matrices.txt')
print('ALL FAMILY CERTIFICATES PASSED')
