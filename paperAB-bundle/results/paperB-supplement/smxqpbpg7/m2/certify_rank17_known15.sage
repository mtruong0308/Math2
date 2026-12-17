# Certify the 15 rank-17 positive definite Delta_3^1 classes found by our
# p=3 Kneser neighbour exploration (12 classes from rank17_test100.json plus
# 3 further det-32 full-root classes from certify_rank17_det32.sage).
# For full-root-rank classes we use the structural criterion; for non-full
# root rank classes we decompose L over R(L) + K (K rootless) and compute
# Stab_{Out(R) x O(K)}(H).  The search is NOT claimed complete: the mass
# fraction of these 15 classes is printed for comparison with the genus mass.
# Run: sage certify_rank17_known15.sage
from sage.all import *
from collections import Counter
import json, time
exec(open('lattice_lib.sage').read())

GENUS_MASS = QQ(642332179) / QQ(74044581737398272000)

def analyze_nonfull(G):
    n = G.nrows()
    roots, simple, C, B = root_simple_data(G)
    r = len(simple)
    comps = components_of_C(C)
    types = [ade_type_from_cartan(C.matrix_from_rows_and_columns(comp, comp))[0]
             for comp in comps]
    M = G * B.transpose()
    ker = M.left_kernel_matrix()
    K = matrix(ZZ, [[ZZ(x) for x in row] for row in ker.rows()]).saturation()
    GK = K * G * K.transpose()
    assert len(QuadraticForm(ZZ, GK).short_vector_list_up_to_length(2)[1]) == 0
    BK = matrix(ZZ, list(B.rows()) + list(K.rows()))
    index = abs(BK.det())
    BKi = BK.inverse()
    def mod1(t): return tuple(QQ(x)-QQ(x).floor() for x in t)
    AR = discr_elements(C)
    AK = [mod1(vector(QQ, list(x.lift()))) for x in IntegralLattice(GK).discriminant_group()]
    def addpair(a, b): return (add_mod1(a[0], b[0]), add_mod1(a[1], b[1]))
    zero = (tuple(QQ(0) for _ in range(r)), tuple(QQ(0) for _ in range(K.nrows())))
    gens = []
    for i in range(n):
        row = BKi.row(i)
        g = (mod1(row[:r]), mod1(row[r:]))
        if g != zero:
            gens.append(g)
    H = {zero}; changed = True
    while changed:
        changed = False
        for x in list(H):
            for g in gens:
                y = addpair(x, g)
                if y not in H:
                    H.add(y); changed = True
    assert len(H)**2 * 8 == len(AR) * len(AK)
    def bilpair(x, y): return bilin(C, x[0], y[0]) + bilin(GK, x[1], y[1])
    All = [(a, k) for a in AR for k in AK]
    Hperp = [x for x in All if all(bilpair(x, h) in ZZ for h in H)]
    reps = []; used = set()
    for x in Hperp:
        if x in used:
            continue
        reps.append(x)
        for h in H:
            used.add(addpair(x, h))
    assert len(reps) == 8
    def qpair(x):
        q = bilin(C, x[0], x[0])/2 + bilin(GK, x[1], x[1])/2
        return q - q.floor()
    qd = Counter(qpair(x) for x in reps)
    assert qd == TARGET_D1, qd
    perms = graph_automorphisms(C)
    OK = IntegralLattice(GK).orthogonal_group()
    gensK = [matrix(QQ, g.matrix()) for g in OK.gens()]
    OKels = []; seenK = set(); queue = [identity_matrix(QQ, K.nrows())]
    while queue:
        Mx = queue.pop(); key = tuple(Mx.list())
        if key in seenK:
            continue
        seenK.add(key); OKels.append(Mx)
        for g in gensK:
            Nx = Mx * g
            if tuple(Nx.list()) not in seenK:
                queue.append(Nx)
    def act_pair(x, p, Mx):
        return (vec_mod1(vector(QQ, list(x[0])) * perm_to_matrix(p)),
                mod1(vector(QQ, list(x[1])) * Mx))
    stab = []
    for p in perms:
        for Mx in OKels:
            if {act_pair(x, p, Mx) for x in H} == H:
                stab.append((p, Mx))
    def cidx(x):
        for i, rep in enumerate(reps):
            if addpair(x, (neg_mod1(rep[0]), neg_mod1(rep[1]))) in H:
                return i
        raise RuntimeError
    acts = [tuple(cidx(act_pair(x, p, Mx)) for x in reps) for p, Mx in stab]
    nontriv = any(a != tuple(range(8)) for a in acts)
    inv_nontriv = False
    for (p, Mx), a in zip(stab, acts):
        if a == tuple(range(8)):
            continue
        ordp = perm_order(p)
        Mk = identity_matrix(QQ, K.nrows()); ordM = 1
        while Mk != identity_matrix(QQ, K.nrows()):
            Mk = Mk * Mx; ordM += 1
            if ordM > 100:
                break
        if lcm(ordp, ordM) == 2:
            inv_nontriv = True
            break
    W = W_order(types)
    return dict(full=False, types=types, nroots=len(roots), rankR=r,
                index=index, K_rank=K.nrows(), K_det=GK.det(),
                W=W, stab=len(stab), aut=W*len(stab),
                surjective=nontriv, involution_nontrivial=inv_nontriv,
                qdist=qd)

data = json.load(open('rank17_seed15.json'))
assert len(data) == 15
rows = []
for class_idx, d in enumerate(data):
    G = matrix(ZZ, d['G'])
    assert G.nrows() == 17 and G.is_symmetric()
    assert all(G[i, i] % 2 == 0 for i in range(17))
    assert G.is_positive_definite() and G.det() == 8
    D = IntegralLattice(G).discriminant_group()
    assert D.cardinality() == 8 and D.invariants() == (2, 2, 2)
    assert Counter(x.q() for x in D) == Counter({QQ(0): 3, QQ(1)/2: 3, QQ(1): 1, QQ(3)/2: 1})
    inv = root_invariant(G)
    if inv[1] == 17:
        info = analyze_full_rank(G)
        rec = dict(full=True, types=[t[0] for t in info['types']],
                   nroots=info['nroots'], rankR=17, index=1,
                   W=info['W'], stab=info['stab_order'], aut=info['aut'],
                   surjective=info['action_nonTrivial'],
                   involution_nontrivial=info['involution_nonTrivial'],
                   qdist=info['qdist'])
    else:
        rec = analyze_nonfull(G)
    assert rec['aut'] == ZZ(d['aut']), (rec['aut'], d['aut'])
    rec['idx'] = class_idx
    rows.append(rec)
    print('class %2d full=%s rankR=%2d roots=%3d types=%-40s |Stab|=%2d |O|=%s '
          'pi_nontrivial=%-5s involution_nontrivial=%-5s' %
          (class_idx, rec['full'], rec['rankR'], rec['nroots'], str(rec['types']),
           rec['stab'], rec['aut'], rec['surjective'], rec['involution_nontrivial']),
          flush=True)

n_ns = sum(1 for r in rows if not r['surjective'])
n_split = sum(1 for r in rows if r['surjective'] and r['involution_nontrivial'])
n_sns = sum(1 for r in rows if r['surjective'] and not r['involution_nontrivial'])
mass_sum = sum(QQ(1)/QQ(r['aut']) for r in rows)
print('TOTAL classes=%d non-surjective=%d split=%d surjective_non_split=%d' %
      (len(rows), n_ns, n_split, n_sns))
print('sum 1/|O(L)| =', mass_sum)
print('genus mass    =', GENUS_MASS)
print('fraction of genus mass covered = %.10f' % float(mass_sum / GENUS_MASS))
assert len(rows) == 15 and n_ns == 5 and n_split == 10 and n_sns == 0
assert mass_sum < GENUS_MASS
print('KNOWN-15 CERTIFICATE PASSED (partial search; 1.45% of genus mass not yet reached)')
