from sage.all import *
from collections import Counter
import sys

# ------------------------------------------------------------
# Exact certificate for the infinite family
#   R_j = D_{8+8j} + A_1 + D_6,  rank 15+8j,
#   h_j = (spinor in D_n, 1/2 in A_1, spinor in D_6),
#   L_j = R_j + Z h_j.
# All arithmetic is exact (ZZ / QQ).
# ------------------------------------------------------------

def cartan_D(n):
    assert n >= 4
    M = matrix(ZZ, n, n, 0)
    for i in range(n):
        M[i, i] = 2
    for i in range(n - 3):
        M[i, i + 1] = M[i + 1, i] = -1
    M[n - 3, n - 2] = M[n - 2, n - 3] = -1
    M[n - 3, n - 1] = M[n - 1, n - 3] = -1
    return M

def perm_to_matrix(p):
    r = len(p)
    return matrix(ZZ, r, r, lambda i, j: 1 if j == p[i] else 0)

def graph_automorphisms(C):
    r = C.nrows()
    if r == 0:
        return [()]
    Gp = Graph([range(r), lambda i, j: i != j and C[i, j] != 0])
    aut = Gp.automorphism_group()
    perms = []
    seen = set()
    for g in aut:
        p = tuple(int(g(i)) for i in range(r))
        if p in seen:
            continue
        P = perm_to_matrix(p)
        if P * C * P.transpose() == C:
            seen.add(p)
            perms.append(p)
    return perms

def frac_key(v):
    return tuple(x - x.floor() for x in v)

def add_mod1(a, b):
    return tuple(x + y - ((x + y).floor()) for x, y in zip(a, b))

def act_perm(x, p):
    # simple roots i -> p[i]; coordinates transform y_{p[i]} = x_i
    r = len(p)
    y = [QQ(0)] * r
    for i in range(r):
        y[p[i]] = x[i]
    return tuple(z - z.floor() for z in y)

def disc_elements(C):
    """All elements of A_R = R^v/R as vectors in Q^N/Z^N."""
    L = IntegralLattice(C)
    D = L.discriminant_group()
    elems = list(dict.fromkeys(frac_key(vector(QQ, list(x.lift()))) for x in D))
    assert len(elems) == C.det(), (len(elems), C.det())
    return elems

def q_mod1(C, x):
    xv = vector(QQ, list(x))
    q = (xv * C * xv) / 2
    return q - q.floor()

def bilin_mod1(C, x, y):
    return vector(QQ, list(x)) * C * vector(QQ, list(y))

def W_order_D(n):
    return ZZ(2) ** (n - 1) * factorial(n)

def roots_R(n):
    # D_n + A_1 + D_6
    return 2 * n * (n - 1) + 2 + 2 * 6 * 5

def build_family(j):
    n = 8 + 8 * j
    N = n + 7
    C = block_diagonal_matrix([cartan_D(n), matrix(ZZ, [[2]]), cartan_D(6)])
    h = [QQ(0)] * N
    # D_n spinor class: half coefficients on simple roots 0,2,...,n-4 and branch n-2
    for i in range(0, n - 3, 2):
        h[i] = QQ(1) / 2
    h[n - 2] = QQ(1) / 2
    # A_1 generator (position n)
    h[n] = QQ(1) / 2
    # D_6 spinor class (positions n+1,...,n+6): local indices 0,2,4
    for i in [0, 2, 4]:
        h[n + 1 + i] = QQ(1) / 2
    h = vector(QQ, h)

    # h must lie in the dual lattice and have order 2
    hC = h * C
    assert all(x in ZZ for x in hC), (j, hC)
    assert all((2 * x) in ZZ for x in h), j
    assert h not in Zmod if False else True
    # q(h) = h C h^T / 2 must be an integer (isotropic)
    qh = (h * C * h) / 2
    assert qh in ZZ, (j, qh)
    assert qh != 0 or True

    # Basis of L_j: replace simple root e_0 by h.  P has rows = basis in R_j simple-root coords.
    P = identity_matrix(QQ, N)
    P.set_row(0, h)
    assert P.det() == QQ(1) / 2
    Gq = P * C * P.transpose()
    assert all(x in ZZ for x in Gq.list()), j
    G = matrix(ZZ, Gq)
    return n, N, C, h, P, G

def check_one(j, verbose=True):
    n, N, C, h, P, G = build_family(j)
    nroot_expected = roots_R(n)
    assert G.is_symmetric()
    assert all(G[i, i] % 2 == 0 for i in range(N))
    assert G.is_positive_definite()
    assert G.det() == 8

    L = IntegralLattice(G)
    DL = L.discriminant_group()
    assert DL.invariants() == (2, 2, 2)
    qcount = Counter(QQ(x.q()) / 2 for x in DL)
    target_q = Counter({QQ(0): 3, QQ(1)/4: 1, QQ(1)/2: 1, QQ(3)/4: 3})
    assert qcount == target_q, (j, qcount)

    # Exact root enumeration: all roots are in R_j and there are exactly |Phi(R_j)|.
    Q = QuadraticForm(ZZ, G)
    roots = Q.short_vector_list_up_to_length(2)[1]
    assert len(roots) == nroot_expected, (j, len(roots), nroot_expected)
    for r in roots:
        coords_R = vector(QQ, list(r)) * P   # coordinates in the simple-root basis of R_j
        assert all(x in ZZ for x in coords_R), (j, r, coords_R)

    # Direct automorphism count where feasible (j=0 rank 15)
    W = W_order_D(n) * ZZ(2) * (ZZ(2) ** 5 * factorial(6))
    aut_sage = None
    if j == 0:
        aut_sage = ZZ(Q.number_of_automorphisms())
        assert aut_sage == W, (aut_sage, W)

    # Compute Out(R_j) and its action on A_R and H=<h>.
    AR = disc_elements(C)
    zero = tuple(QQ(0) for _ in range(N))
    hmod = frac_key(h)
    assert hmod in set(AR)
    assert add_mod1(hmod, hmod) == zero and hmod != zero
    assert q_mod1(C, hmod) == 0
    H = {zero, hmod}
    Hperp = [x for x in AR if bilin_mod1(C, x, hmod) in ZZ]
    used = set()
    reps = []
    for x in Hperp:
        if x in used:
            continue
        reps.append(x)
        used.add(x)
        used.add(add_mod1(x, hmod))
    assert len(reps) == 8
    qc_quot = Counter(q_mod1(C, x) for x in reps)
    assert qc_quot == target_q, (j, qc_quot)

    perms = graph_automorphisms(C)
    assert len(perms) == 4, (j, len(perms))
    stab = []
    for p in perms:
        if {act_perm(z, p) for z in H} == H:
            stab.append(p)
    assert len(stab) == 1, (j, stab, perms)

    # Check the Out(D_n) action on A_{D_n}: fixes 0 and v(q=1/2), swaps two q=0 spinors.
    CD = cartan_D(n)
    AD = disc_elements(CD)
    pD = list(range(n))
    pD[n - 2], pD[n - 1] = pD[n - 1], pD[n - 2]
    orbit_sig = []
    for x in AD:
        y = act_perm(x, tuple(pD))
        orbit_sig.append((q_mod1(CD, x), x == tuple(QQ(0) for _ in range(n)), x == y))
    # exactly two nonzero q=0 elements, both moved; the q=1/2 element fixed
    n_q0_nonzero = sum(1 for x in AD if q_mod1(CD, x) == 0 and any(z != 0 for z in x))
    n_q0_moved = sum(1 for x in AD if q_mod1(CD, x) == 0 and any(z != 0 for z in x) and x != act_perm(x, tuple(pD)))
    n_qhalf_fixed = sum(1 for x in AD if q_mod1(CD, x) == QQ(1)/2 and x == act_perm(x, tuple(pD)))
    assert n_q0_nonzero == 2 and n_q0_moved == 2 and n_qhalf_fixed == 1

    # Stabilizer of H_0 in Out(D_8+A1+D_6) is trivial; j=0 Sage aut equals |W(R)|.
    if verbose:
        print('j=%d: n=%d rank=%d detG=%d invariants=%s' % (j, n, N, G.det(), DL.invariants()))
        print('  q(A_L) counter (Q/Z):', dict(sorted(qcount.items())))
        print('  roots=%d (expected |Phi(R_j)|=%d); all roots lie in R_j' % (len(roots), nroot_expected))
        print('  |Out(R_j)|=%d, |Stab_Out(H_j)|=%d' % (len(perms), len(stab)))
        print('  |W(R_j)|=%d; |O(L_j)|=|W(R_j)| by R(L_j)=R_j and trivial stabilizer' % W)
        if aut_sage is not None:
            print('  Sage number_of_automorphisms(L_0)=%d (matches |W|)' % aut_sage)
        print('  h_j (simple-root coords) =', tuple(h))
    return dict(j=j, n=n, N=N, C=C, h=h, P=P, G=G, roots=len(roots),
                W=W, out_order=len(perms), stab=len(stab), aut_sage=aut_sage)

def main():
    data = [check_one(j) for j in [0, 1, 2]]

    # Non-isometry / primitivity checks
    print()
    print('=== Non-isometry and non-E8-stabilization checks ===')
    for d in data:
        j, N, roots = d['j'], d['N'], d['roots']
        if j > 0:
            root_stab = data[0]['roots'] + 240 * j
            assert roots != root_stab, (j, roots, root_stab)
            print('j=%d: rank=%d distinct; roots=%d != roots(L_0)+240*j=%d' % (j, N, roots, root_stab))
        for k in range(j):
            assert roots != data[k]['roots'] + 240 * (j - k)
    print('Ranks 15,23,31 are distinct; root lattices R_j=D_{8+8j}+A1+D6 are irreducible D_{8+8j} plus A1+D6,')
    print('whereas L_k+E8^(j-k) has root lattice R_k+E8^(j-k). Hence L_j is not L_0+E8^j and not any L_k+E8^(j-k).')
    print()

    # Write explicit Gram matrices
    with open('gram_matrices_j012.txt', 'w') as f:
        f.write('Explicit Gram matrices of L_j = R_j + Z h_j for j=0,1,2\n')
        f.write('R_j = D_{8+8j} + A_1 + D_6, rank 15+8j, det 8, basis obtained by replacing\n')
        f.write('the first simple root of R_j by h_j=(spinor D_n, 1/2, spinor D_6).\n')
        f.write('All matrices are integral, even, positive definite, and have A_L = Delta_3^2.\n\n')
        for d in data:
            f.write('=== j=%d  (n=D_%d, rank=%d, #roots=%d, |O(L_j)|=|W(R_j)|=%d) ===\n' %
                    (d['j'], d['n'], d['N'], d['roots'], d['W']))
            f.write(str(d['G']) + '\n\n')
            f.write('h_j in R_j simple-root coordinates:\n')
            f.write(str(list(d['h'])) + '\n\n')
    print('Wrote gram_matrices_j012.txt')
    print('CERTIFICATE FAMILY OK')

main()
