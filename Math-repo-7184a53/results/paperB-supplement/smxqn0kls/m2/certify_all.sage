# -*- mode: python -*-
# Exact certification of the isometry classes of even positive definite lattices
# of rank 2,6,10,14 with determinant 4 and discriminant form A_1^2+ or A_1^2-,
# of the Smith-Minkowski-Siegel mass formula check, and of surjectivity/splitting
# of O(L) -> Aut(A_L,q_L) = C2.
#
# Run: sage certify_all.sage
# Requires Sage 10.8 (exact integer/rational arithmetic). No floating point.

from sage.all import *
from sage.quadratic_forms.quadratic_form import QuadraticForm
import itertools, sys

def Dmat(n):
    M = matrix(ZZ, n, n)
    for i in range(n):
        M[i, i] = 2
    for i in range(n - 3):
        M[i, i + 1] = -1; M[i + 1, i] = -1
    for j in [n - 2, n - 1]:
        M[n - 3, j] = -1; M[j, n - 3] = -1
    return M

def E8mat():
    # branch node 0: arms of lengths 1, 2, 4
    edges = [(0,1),(0,2),(2,3),(0,4),(4,5),(5,6),(6,7)]
    M = matrix(ZZ, 8, 8)
    for i in range(8): M[i, i] = 2
    for i, j in edges:
        M[i, j] = -1; M[j, i] = -1
    return M

def E7mat():
    # branch node 0: arms of lengths 1, 2, 3
    edges = [(0,1),(0,2),(2,3),(0,4),(4,5),(5,6)]
    M = matrix(ZZ, 7, 7)
    for i in range(7): M[i, i] = 2
    for i, j in edges:
        M[i, j] = -1; M[j, i] = -1
    return M

def A1sq_mat():
    return matrix(ZZ, [[2, 0], [0, 2]])

def discr_group(G):
    """SNF data for A_L = L*/L.  Returns coordinates mod d_i, generators x_i in L*."""
    n = G.nrows()
    D, U, V = G.smith_form()
    ds = [ZZ(D[i, i]) for i in range(n)]
    gens = []
    coords = []
    for i in range(n):
        d = ds[i]
        if d > 1:
            gens.append(V.column(i) / d)
            coords.append(d)
    return coords, gens, ds, U, V

def class_coords(G, x, data=None):
    """Coordinates of the class of x in L*/L in the SNF basis (requires x in L*)."""
    if data is None:
        coords, gens, ds, U, V = discr_group(G)
    else:
        coords, gens, ds, U, V = data
    n = G.nrows()
    # G x is integral; U G x = sum c_i e_i modulo D Z^n
    w = U * (G * x)
    ans = []
    k = 0
    for i in range(n):
        if ds[i] > 1:
            ans.append(ZZ(w[i]) % ds[i])
    return tuple(ans)

def discr_data(G):
    coords, gens, ds, U, V = discr_group(G)
    n = G.nrows()
    data = (coords, gens, ds, U, V)
    elems = list(itertools.product(*[range(d) for d in coords]))
    vec = {}
    q = {}
    for c in elems:
        x = sum((c[i] * gens[i] for i in range(len(gens))),
                start=vector(QQ, n, [0] * n))
        vec[c] = x
        val = (x * G * x) / 2
        q[c] = val - floor(val)
    # enumerate all automorphisms of the finite quadratic module
    auts = []
    basis = [tuple(1 if j == i else 0 for j in range(len(coords)))
             for i in range(len(coords))]
    # images of basis elements must have order dividing coords[i]
    def order_divides(c, d):
        return all((d * t) % coords[j] == 0 for j, t in enumerate(c))
    choices = [[c for c in elems if any(c) and order_divides(c, coords[i])]
               for i in range(len(coords))]
    for imgs in itertools.product(*choices):
        mp = {}
        for c in elems:
            res = [0] * len(coords)
            for i, ci in enumerate(c):
                for _ in range(ci):
                    res = [(res[j] + imgs[i][j]) % coords[j]
                           for j in range(len(coords))]
            mp[c] = tuple(res)
        if len(set(mp.values())) != len(elems):
            continue
        if any(q[mp[c]] != q[c] for c in elems):
            continue
        auts.append(mp)
    uniq = {tuple(sorted(mp.items())): mp for mp in auts}
    auts = list(uniq.values())
    return coords, elems, vec, q, auts, data

def q_multiset(q):
    from collections import Counter
    return sorted(Counter(q.values()).items())

def discr_name(q):
    ms = q_multiset(q)
    if ms == [(0, 1), (QQ(1)/4, 2), (QQ(1)/2, 1)]:
        return "A_1^2+"
    if ms == [(0, 1), (QQ(1)/2, 1), (QQ(3)/4, 2)]:
        return "A_1^2-"
    return "other:" + str(ms)

def identify_root_component(nroots, nrank):
    for n in range(1, 30):
        if nrank == n and nroots == n * (n + 1):
            return ("A", n)
    for n in range(4, 30):
        if nrank == n and nroots == 2 * n * (n - 1):
            return ("D", n)
    if nrank == 6 and nroots == 72: return ("E", 6)
    if nrank == 7 and nroots == 126: return ("E", 7)
    if nrank == 8 and nroots == 240: return ("E", 8)
    raise ValueError(("unidentified root component", nroots, nrank))

def weyl_order(comp):
    typ, n = comp
    if typ == "A": return ZZ(factorial(n + 1))
    if typ == "D": return ZZ(2) ** (n - 1) * factorial(n)
    if typ == "E":
        return {6: ZZ(51840), 7: ZZ(2903040), 8: ZZ(696729600)}[n]
    raise ValueError(comp)

def root_system(G):
    Q = QuadraticForm(ZZ, G)
    n = G.nrows()
    roots = [vector(ZZ, r) for r in Q.short_vector_list_up_to_length(2)[1]]  # Q(x)=1, norm^2=2
    R = len(roots)
    parent = list(range(R))
    def find(a):
        while parent[a] != a:
            parent[a] = parent[parent[a]]; a = parent[a]
        return a
    def union(a, b):
        ra, rb = find(a), find(b)
        if ra != rb: parent[ra] = rb
    ip = [[ZZ(roots[i] * G * roots[j]) for j in range(R)] for i in range(R)]
    for i in range(R):
        for j in range(i + 1, R):
            if ip[i][j] != 0:
                union(i, j)
    from collections import defaultdict
    comps = defaultdict(list)
    for i in range(R):
        comps[find(i)].append(i)
    types = []
    for c in comps.values():
        rk = matrix(QQ, [roots[i] for i in c]).rank()
        types.append(identify_root_component(len(c), rk))
    types.sort()
    # sanity: all root inner products are in {0, +-1} off-diagonal, +-2 diagonal
    for i in range(R):
        for j in range(R):
            v = ip[i][j]
            if i == j:
                assert v == 2
            else:
                assert v in (-2, -1, 0, 1)
    W = ZZ(1)
    for t in types: W *= weyl_order(t)
    return types, R, W

def is_swap_matrix(n, i, j):
    M = identity_matrix(ZZ, n)
    M[i, i] = 0; M[j, j] = 0
    M[i, j] = 1; M[j, i] = 1
    return M

def block_swap_matrix(m):
    M = matrix(ZZ, 2 * m, 2 * m)
    M[0:m, m:2*m] = identity_matrix(ZZ, m)
    M[m:2*m, 0:m] = identity_matrix(ZZ, m)
    return M

def L4_gram_from_glue():
    # R = D_12 + A_1 + A_1, glue by isotropic h = (0,1,1,1) in A_R
    R = block_diagonal_matrix(Dmat(12), A1sq_mat())
    coords, gens, ds, U, V = discr_group(R)
    h = (0, 1, 1, 1)
    x0 = sum((h[i] * gens[i] for i in range(len(gens))),
             start=vector(QQ, 14, [0] * 14))
    den = lcm([t.denominator() for t in x0])
    rows = [vector(ZZ, 14, [den if i == j else 0 for j in range(14)])
            for i in range(14)]
    rows.append(vector(ZZ, [ZZ(t * den) for t in x0]))
    H = matrix(ZZ, rows).hermite_form()
    B = matrix(ZZ, [r for r in H.rows() if any(r)]) / den
    G = matrix(ZZ, B * R * B.transpose())
    return G, R, B, x0

def aut_disc(G):
    coords, elems, vec, q, auts, data = discr_data(G)
    assert len(auts) == 2, ("Aut(A,q) order != 2", len(auts))
    tau = None
    for mp in auts:
        if any(mp[c] != c for c in elems):
            tau = mp
    assert tau is not None
    return coords, elems, vec, q, auts, tau, data

def check_lattice(name, G, expected_type, expected_roots, M, verbose=True):
    n = G.nrows()
    assert G == G.transpose(), (name, "not symmetric")
    assert all(G[i, j] in ZZ for i in range(n) for j in range(n))
    assert all(G[i, i] % 2 == 0 for i in range(n)), (name, "not even")
    assert G.det() == 4, (name, G.det())
    assert G.is_positive_definite(), (name, "not positive definite")
    coords, elems, vec, q, auts, tau, data = aut_disc(G)
    tname = discr_name(q)
    assert tname == expected_type, (name, tname, expected_type)
    types, nroots, W = root_system(G)
    Q = QuadraticForm(ZZ, G)
    aut = ZZ(Q.number_of_automorphisms())
    assert aut == 2 * W, (name, aut, W)
    # -I acts trivially on A_L (A_L has exponent 2)
    ident = {c: c for c in elems}
    assert all(class_coords(G, -vec[c], data) == c for c in elems)
    # check explicit involution M
    assert M.nrows() == n and M.ncols() == n
    assert all(M[i, j] in ZZ for i in range(n) for j in range(n))
    assert M.transpose() * G * M == G, (name, "M not an isometry")
    assert M * M == identity_matrix(ZZ, n), (name, "M not an involution")
    perm = {c: class_coords(G, M * vec[c], data) for c in elems}
    assert all(q[perm[c]] == q[c] for c in elems)
    assert perm == tau, (name, "explicit involution does not act as tau")
    nonfixed = [c for c in elems if perm[c] != c]
    assert len(nonfixed) > 0 and perm != ident
    if verbose:
        print(f"{name:14s} rank={n:2d} det=4 disc={tname:6s} roots={nroots:3d} "
              f"root_sys={types} |W(R)|={W} |O(L)|={aut} |O#|={W} "
              f"tau_nonfixed={nonfixed}")
    return dict(name=name, G=G, n=n, type=tname, roots=types, nroots=nroots,
                W=W, aut=aut, tau=tau, M=M, elems=elems, vec=vec, q=q,
                data=data, coords=coords)

from sage.version import version as sage_version
print("Sage version:", sage_version)
print()

# ---------------------------------------------------------------------------
# Define the eight lattices (ranks 2, 6, 10, 14).
# ---------------------------------------------------------------------------
E8 = E8mat(); E7 = E7mat(); A1sq = A1sq_mat()
G_A1sq = A1sq
G_D6 = Dmat(6)
G_D10 = Dmat(10)
G_E8A1 = block_diagonal_matrix(E8, A1sq)
G_D14 = Dmat(14)
G_E8D6 = block_diagonal_matrix(E8, Dmat(6))
G_E7sq = block_diagonal_matrix(E7, E7)
G_L4, R_L4, B_L4, x0_L4 = L4_gram_from_glue()
print("L4 glue construction: R = D12 + A1^2, x0 =", x0_L4)
print("L4 Gram matrix:")
for row in G_L4.rows(): print("   ", list(row))
print()

# Explicit involution matrices (in the corresponding basis).
M_A1sq = is_swap_matrix(2, 0, 1)
M_D6 = is_swap_matrix(6, 4, 5)          # D6 fork ends
M_D10 = is_swap_matrix(10, 8, 9)        # D10 fork ends
M_E8A1 = is_swap_matrix(10, 8, 9)       # A1^2 coordinate swap
M_D14 = is_swap_matrix(14, 12, 13)      # D14 fork ends
M_E8D6 = is_swap_matrix(14, 12, 13)     # D6 fork ends
M_E7sq = block_swap_matrix(7)           # exchange the two E7 summands
M_L4 = identity_matrix(ZZ, 14)
M_L4[12, 12] = 0; M_L4[13, 13] = 0
M_L4[12, 0] = -1; M_L4[12, 13] = -1
M_L4[13, 0] = -1; M_L4[13, 12] = -1

res = {}
res['A1sq'] = check_lattice('A1^2 (r2)', G_A1sq, 'A_1^2+', [('A',1),('A',1)], M_A1sq)
res['D6']   = check_lattice('D6 (r6)', G_D6, 'A_1^2-', [('D',6)], M_D6)
res['D10']  = check_lattice('D10 (r10)', G_D10, 'A_1^2+', [('D',10)], M_D10)
res['E8A1'] = check_lattice('E8+A1^2 (r10)', G_E8A1, 'A_1^2+', [('A',1),('A',1),('E',8)], M_E8A1)
res['D14']  = check_lattice('D14 (r14)', G_D14, 'A_1^2-', [('D',14)], M_D14)
res['E8D6'] = check_lattice('E8+D6 (r14)', G_E8D6, 'A_1^2-', [('D',6),('E',8)], M_E8D6)
res['E7sq'] = check_lattice('E7+E7 (r14)', G_E7sq, 'A_1^2-', [('E',7),('E',7)], M_E7sq)
res['L4']   = check_lattice('L4 (r14)', G_L4, 'A_1^2-', [('A',1),('A',1),('D',12)], M_L4)
print()

# ---------------------------------------------------------------------------
# Mass formula (Smith-Minkowski-Siegel / Conway-Sloane, exact rationals).
# ---------------------------------------------------------------------------
print("Mass formula checks (Conway-Sloane implementation in Sage, exact QQ):")
groups = [
    ("rank 2  disc A_1^2+", ['A1sq']),
    ("rank 6  disc A_1^2-", ['D6']),
    ("rank 10 disc A_1^2+", ['D10', 'E8A1']),
    ("rank 14 disc A_1^2-", ['D14', 'E8D6', 'E7sq', 'L4']),
]
for label, keys in groups:
    masses = []
    total = QQ(0)
    for k in keys:
        Q = QuadraticForm(ZZ, res[k]['G'])
        m = Q.conway_mass()
        assert m in QQ
        masses.append(m)
        total += QQ(1) / res[k]['aut']
        print(f"  {label}: {res[k]['name']}: 1/|O| = {QQ(1)/res[k]['aut']}, mass = {m}, genus symbol = {Q.CS_genus_symbol_list()}")
    assert len(set(masses)) == 1, (label, masses)
    mass = masses[0]
    print(f"  => sum 1/|O| = {total}; mass = {mass}; EQUAL = {total == mass}")
    assert total == mass, (label, total, mass)
    print()
print("All mass equalities hold: completeness certified.")
print()

# ---------------------------------------------------------------------------
# Pairwise non-isometry (distinct root systems in each genus).
# ---------------------------------------------------------------------------
for label, keys in groups:
    rs = [tuple(res[k]['roots']) for k in keys]
    assert len(set(rs)) == len(keys), (label, rs)
print("Pairwise non-isometry in each genus certified by distinct root systems.")
print()

# ---------------------------------------------------------------------------
# Gluing check for R = D12 + A1 + A1 (rank 14, det 16).
# ---------------------------------------------------------------------------
print("Gluing check for R = D12 + A1^2:")
coords_R, gens_R, ds_R, U_R, V_R = discr_group(R_L4)
data_R = (coords_R, gens_R, ds_R, U_R, V_R)
elems_R = list(itertools.product(*[range(d) for d in coords_R]))
vec_R = {}
q_R = {}
for c in elems_R:
    x = sum((c[i] * gens_R[i] for i in range(len(gens_R))),
            start=vector(QQ, 14, [0] * 14))
    vec_R[c] = x
    val = (x * R_L4 * x) / 2
    q_R[c] = val - floor(val)
def bil_R(x, y):
    b = x * R_L4 * y
    return b - floor(b)
iso_R = [c for c in elems_R if any(c) and q_R[c] == 0]
print("  isotropic nonzero classes of A_R:", iso_R)
assert len(iso_R) == 3
def glue_from_h(h):
    x0 = vec_R[h]
    den = lcm([t.denominator() for t in x0])
    rows = [vector(ZZ, 14, [den if i == j else 0 for j in range(14)]) for i in range(14)]
    rows.append(vector(ZZ, [ZZ(t * den) for t in x0]))
    H = matrix(ZZ, rows).hermite_form()
    B = matrix(ZZ, [r for r in H.rows() if any(r)]) / den
    G = matrix(ZZ, B * R_L4 * B.transpose())
    return G
for h in iso_R:
    G = glue_from_h(h)
    Q = QuadraticForm(ZZ, G)
    # quotient H^perp / H discriminant form
    perp = [c for c in elems_R if bil_R(vec_R[h], vec_R[c]) == 0]
    Hset = {(0,)*len(coords_R), h}
    def cadd(a, b):
        return tuple((a[i] + b[i]) % coords_R[i] for i in range(len(coords_R)))
    seen = set(); reps = []
    for c in perp:
        if c in seen: continue
        reps.append(c); seen.add(c); seen.add(cadd(c, h))
    vals = sorted(q_R[c] for c in reps)
    matches = []
    for key in ['D14', 'E8D6', 'E7sq', 'L4']:
        if Q.is_globally_equivalent_to(QuadraticForm(ZZ, res[key]['G'])):
            matches.append(key)
    print(f"  glue h={h}: quotient q-values={vals}, matches={matches}")
    assert vals == [0, QQ(1)/2, QQ(3)/4, QQ(3)/4]
    assert matches == (['D14'] if h == (1,1,1,1) else ['L4'])
print()

# ---------------------------------------------------------------------------
# Deterministic p=3 neighbor checks (Kneser).
# ---------------------------------------------------------------------------
print("Deterministic p=3 Kneser neighbor checks:")
def p_neighbor(G, v, p=3):
    Q = QuadraticForm(ZZ, G)
    return Q.find_p_neighbor_from_vec(p, vector(ZZ, v)).lll()
checks = [
    ('D10 -> E8+A1^2', G_D10, (0,1,0,1,0,1,0,1,0,2), G_E8A1),
    ('D14 -> L4', G_D14, (0,0,1,0,1,0,1,0,1,0,1,0,0,1), G_L4),
    ('E8+D6 -> E7^2', G_E8D6, (0,0,0,0,0,0,1,2,1,0,1,0,0,1), G_E7sq),
]
for label, Gsrc, v, Gtgt in checks:
    Qn = p_neighbor(Gsrc, v, 3)
    ok = Qn.is_globally_equivalent_to(QuadraticForm(ZZ, Gtgt))
    print(f"  {label}: p=3 neighbor vector {v} is isometric to target = {ok}")
    assert ok
print()

# ---------------------------------------------------------------------------
# Final summary table.
# ---------------------------------------------------------------------------
print("FINAL SUMMARY (all 8 classes, O#(L) = W(R(L)), pi surjective, extension splits):")
print(f"{'name':18s} {'rank':>4s} {'disc':>6s} {'roots':>5s} {'|O(L)|':>18s} {'|O#(L)|':>18s} {'section?':>8s}")
for k in ['A1sq','D6','D10','E8A1','D14','E8D6','E7sq','L4']:
    r = res[k]
    print(f"{r['name']:18s} {r['n']:4d} {r['type']:>6s} {r['nroots']:5d} {r['aut']:18d} {r['W']:18d} {'YES':>8s}")
print()
print("ALL ASSERTIONS PASSED.")
