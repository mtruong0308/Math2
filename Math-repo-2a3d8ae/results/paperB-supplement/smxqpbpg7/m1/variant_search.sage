from sage.all import *
from collections import Counter

# ------------------------------------------------------------
# Exhaustive rank-15 and rank-23 ADE root-lattice/glue search
# for det R = 32 (index-2 glue H=<h>, det L=8, A_L=Delta_3^2)
# with full root lattice R(L)=R, plus determinant-8 (H=0) check.
# Exact Sage ZZ/QQ arithmetic throughout.
# ------------------------------------------------------------

def cartan_A(n):
    M = matrix(ZZ, n, n, 0)
    for i in range(n): M[i, i] = 2
    for i in range(n - 1): M[i, i + 1] = M[i + 1, i] = -1
    return M

def cartan_D(n):
    assert n >= 4
    M = matrix(ZZ, n, n, 0)
    for i in range(n): M[i, i] = 2
    for i in range(n - 3): M[i, i + 1] = M[i + 1, i] = -1
    M[n - 3, n - 2] = M[n - 2, n - 3] = -1
    M[n - 3, n - 1] = M[n - 1, n - 3] = -1
    return M

def cartan_E7():
    return matrix(ZZ, [[2,-1,0,0,0,0,0],[-1,2,-1,0,0,0,0],[0,-1,2,-1,0,0,-1],
                       [0,0,-1,2,-1,0,0],[0,0,0,-1,2,-1,0],[0,0,0,0,-1,2,0],
                       [0,0,-1,0,0,0,2]])

def cartan_E8():
    return matrix(ZZ, [[2,-1,0,0,0,0,0,0],[-1,2,-1,0,0,0,0,0],[0,-1,2,-1,0,0,0,-1],
                       [0,0,-1,2,-1,0,0,0],[0,0,0,-1,2,-1,0,0],[0,0,0,0,-1,2,-1,0],
                       [0,0,0,0,0,-1,2,0],[0,0,-1,0,0,0,0,2]])

def comp_matrix(typ, r):
    if typ == 'A': return cartan_A(r)
    if typ == 'D': return cartan_D(r)
    if typ == 'E7': return cartan_E7()
    if typ == 'E8': return cartan_E8()
    raise ValueError

def nroots_comp(typ, r):
    if typ == 'A': return r * (r + 1)
    if typ == 'D': return 2 * r * (r - 1)
    if typ == 'E7': return 126
    if typ == 'E8': return 240
    raise ValueError

def components_for(N):
    # All ADE components with determinant a power of 2 and rank <= N.
    comps = []
    for k in [1, 3, 7, 15, 31]:
        if k <= N: comps.append(('A%d' % k, k, k + 1, 'A', k))
    for k in range(4, N + 1):
        comps.append(('D%d' % k, k, 4, 'D', k))
    if N >= 7: comps.append(('E7', 7, 2, 'E7', 7))
    if N >= 8: comps.append(('E8', 8, 1, 'E8', 8))
    comps.sort(key=lambda c: (c[1], c[0]))
    return comps

def gen_multisets(N, target):
    comps = components_for(N)
    res = []
    def rec(start, rem_rank, rem_det, chosen):
        if rem_rank == 0:
            if rem_det == 1:
                res.append(tuple(chosen))
            return
        if rem_det <= 0:
            return
        for idx in range(start, len(comps)):
            name, r, d, t, rr = comps[idx]
            if r > rem_rank or rem_det % d != 0:
                continue
            chosen.append(comps[idx])
            rec(idx, rem_rank - r, rem_det // d, chosen)
            chosen.pop()
    rec(0, N, target, [])
    return res

def perm_to_matrix(p):
    r = len(p)
    return matrix(ZZ, r, r, lambda i, j: 1 if j == p[i] else 0)

def graph_automorphisms(C):
    r = C.nrows()
    if r == 0: return [()]
    Gp = Graph([range(r), lambda i, j: i != j and C[i, j] != 0])
    aut = Gp.automorphism_group()
    perms = []; seen = set()
    for g in aut:
        p = tuple(int(g(i)) for i in range(r))
        if p in seen: continue
        P = perm_to_matrix(p)
        if P * C * P.transpose() == C:
            seen.add(p); perms.append(p)
    return perms

def frac_key(v): return tuple(x - x.floor() for x in v)
def add_mod1(a, b): return tuple(x + y - ((x + y).floor()) for x, y in zip(a, b))
def act_perm(x, p):
    r = len(p); y = [QQ(0)] * r
    for i in range(r): y[p[i]] = x[i]
    return tuple(z - z.floor() for z in y)

def disc_elements(C):
    D = IntegralLattice(C).discriminant_group()
    elems = list(dict.fromkeys(frac_key(vector(QQ, list(x.lift()))) for x in D))
    assert len(elems) == C.det()
    return elems

def q_mod1(C, x):
    xv = vector(QQ, list(x)); q = (xv * C * xv) / 2
    return q - q.floor()

def dedup_orbit(hlist, perms):
    todo = set(hlist); reps = []
    while todo:
        h = next(iter(todo)); reps.append(h)
        todo -= {act_perm(h, p) for p in perms}
    return reps

TARGET_Q = Counter({QQ(0): 3, QQ(1)/4: 1, QQ(1)/2: 1, QQ(3)/4: 3})

def analyze_det32(N, verbose=True):
    multis = gen_multisets(N, 32)
    if verbose:
        print('=== Exhaustive det-32 ADE search: rank %d, %d root systems, index-2 isotropic H ===' % (N, len(multis)))
    records = []
    for multi in multis:
        names = tuple(c[0] for c in multi)
        C = block_diagonal_matrix([comp_matrix(c[3], c[4]) for c in multi])
        expected_roots = sum(nroots_comp(c[3], c[4]) for c in multi)
        elements = disc_elements(C)
        assert len(elements) == 32
        zero = tuple(QQ(0) for _ in range(N))
        perms = graph_automorphisms(C)
        good = []
        for h in elements:
            if h == zero or add_mod1(h, h) != zero:
                continue
            hv = vector(QQ, list(h))
            if (hv * C * hv) / 2 not in ZZ:
                continue
            Hperp = [x for x in elements if (vector(QQ, list(x)) * C * hv) in ZZ]
            used = set(); reps = []
            for x in Hperp:
                if x in used: continue
                reps.append(x); used.add(x); used.add(add_mod1(x, h))
            if len(reps) != 8:
                continue
            if Counter(q_mod1(C, x) for x in reps) != TARGET_Q:
                continue
            Hset = {zero, h}
            stab = sum(1 for p in perms if {act_perm(z, p) for z in Hset} == Hset)
            # Basis of overlattice: replace first nonzero coordinate of h
            k = next(i for i in range(N) if h[i] != 0)
            P = identity_matrix(QQ, N); P.set_row(k, hv)
            Gq = P * C * P.transpose()
            if not all(x in ZZ for x in Gq.list()):
                continue
            G = matrix(ZZ, Gq)
            if not G.is_positive_definite():
                continue
            roots = len(QuadraticForm(ZZ, G).short_vector_list_up_to_length(2)[1])
            if roots == expected_roots:       # full root lattice R(L)=R
                good.append((h, stab, roots))
        if good:
            byh = {h: (stab, roots) for h, stab, roots in good}
            orbit_reps = dedup_orbit([h for h, _, _ in good], perms)
            info = [(h, byh[h][0], byh[h][1]) for h in orbit_reps]
            records.append((names, expected_roots, len(perms), info))
            if verbose:
                sd = Counter(stab for _, stab, _ in info)
                print('R=%-38s rootR=%4d |Out|=%2d full-root Out-orbits=%d Stab sizes=%s' %
                      ('+'.join(names), expected_roots, len(perms), len(info), dict(sorted(sd.items()))))
                for h, stab, roots in info:
                    if stab == 1:
                        print('    TRIVIAL STABILIZER glue h = %s' % (h,))
    return records

def analyze_det8(N, verbose=True):
    multis = gen_multisets(N, 8)
    if verbose:
        print('=== Exhaustive det-8 ADE search: rank %d, %d root systems, H=0 ===' % (N, len(multis)))
    records = []
    for multi in multis:
        names = tuple(c[0] for c in multi)
        C = block_diagonal_matrix([comp_matrix(c[3], c[4]) for c in multi])
        elements = disc_elements(C)
        zero = tuple(QQ(0) for _ in range(N))
        # A_R must have order 8, exponent 2 and q distribution of Delta_3^2
        if len(elements) != 8: continue
        if any(add_mod1(x, x) != zero for x in elements): continue
        if Counter(q_mod1(C, x) for x in elements) != TARGET_Q: continue
        perms = graph_automorphisms(C)
        # H=0 is fixed by all of Out(R); full root lattice is R itself
        records.append((names, len(perms)))
        if verbose:
            print('R=%-38s A_R=Delta_3^2, |Out|=|Stab_Out(0)|=%d' % ('+'.join(names), len(perms)))
    return records

def main():
    r15_32 = analyze_det32(15)
    print()
    r23_32 = analyze_det32(23)
    print()
    r15_8 = analyze_det8(15)
    print()

    # Exact summary assertions for the rank-15 det-32 search.
    trivial15 = [r for r in r15_32 if any(stab == 1 for _, stab, _ in r[3])]
    assert len(trivial15) == 1 and trivial15[0][0] == ('A1', 'D6', 'D8'), trivial15
    # Rank-15 det-8 check: no trivial stabilizer.
    assert all(out > 1 for _, out in r15_8)

    # Rank-23 det-32 trivial-stabilizer root systems found by the exhaustive search.
    trivial23 = [tuple(r[0]) for r in r23_32 if any(stab == 1 for _, stab, _ in r[3])]
    expected23 = {
        ('A1','A1','E7','D14'),
        ('A1','D6','D8','E8'),
        ('A1','D6','D16'),
        ('A1','E7','E7','D8'),
        ('A1','D8','D14'),
        ('A1','D10','D12'),
        ('D6','E7','D10')
    }
    assert set(trivial23) == expected23, (trivial23, expected23)

    print('Rank-15 det-32 full-root, trivial-stabilizer root systems:', ['+'.join(t[0]) for t in trivial15])
    print('Rank-23 det-32 full-root, trivial-stabilizer root systems:')
    for t in sorted(expected23):
        print('   ', '+'.join(t))
    print('Rank-15 det-8 (H=0) cases all have |Out(R)|=|Stab|>1.')
    print('VARIANT SEARCH CERTIFICATE OK')

main()
