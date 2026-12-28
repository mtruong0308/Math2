from sage.all import *
from collections import Counter

# Exact checks of the rank-15+8j ADE variant families (det R=32, index-2 glue)
# besides the main family D_{8+8j}+A1+D6.

def cartan_A(n):
    M = matrix(ZZ, n, n, 0)
    for i in range(n): M[i, i] = 2
    for i in range(n - 1): M[i, i + 1] = M[i + 1, i] = -1
    return M

def cartan_D(n):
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

def comp_matrix(t):
    typ, r = t
    if typ == 'A': return cartan_A(r)
    if typ == 'D': return cartan_D(r)
    if typ == 'E7': return cartan_E7()
    if typ == 'E8': return cartan_E8()
    if typ == 'A1': return matrix(ZZ, [[2]])
    raise ValueError(t)

def comp_rank(t):
    if t[0] == 'A1': return 1
    if t[0] in ('A','D'): return t[1]
    if t[0] == 'E7': return 7
    if t[0] == 'E8': return 8
    raise ValueError(t)

def comp_roots(t):
    typ, r = t
    if typ == 'A1': return 2
    if typ == 'A': return r * (r + 1)
    if typ == 'D': return 2 * r * (r - 1)
    if typ == 'E7': return 126
    if typ == 'E8': return 240
    raise ValueError(t)

def comp_W(t):
    typ, r = t
    if typ == 'A1': return ZZ(2)
    if typ == 'A': return factorial(r + 1)
    if typ == 'D': return ZZ(2) ** (r - 1) * factorial(r)
    if typ == 'E7': return ZZ(2903040)
    if typ == 'E8': return ZZ(696729600)
    raise ValueError(t)

def D_spinor(m):
    h = [QQ(0)] * m
    for i in range(0, m - 3, 2):
        h[i] = QQ(1) / 2
    h[m - 2] = QQ(1) / 2
    return h

def A1_gen(): return [QQ(1) / 2]
def E7_gen(): return [QQ(0), QQ(0), QQ(0), QQ(1)/2, QQ(0), QQ(1)/2, QQ(1)/2]
def E8_zero(): return [QQ(0)] * 8
def zero(m): return [QQ(0)] * m

def comp_h(t, mode):
    typ, r = t
    if typ == 'D':
        return D_spinor(r) if mode == 'spinor' else zero(r)
    if typ == 'A1':
        return A1_gen() if mode == 'gen' else zero(1)
    if typ == 'E7':
        return E7_gen() if mode == 'gen' else zero(7)
    if typ == 'E8':
        return zero(8)
    if typ == 'A':
        return zero(r)
    raise ValueError

def perm_to_matrix(p):
    r = len(p)
    return matrix(ZZ, r, r, lambda i, j: 1 if j == p[i] else 0)

def graph_automorphisms(C):
    r = C.nrows(); Gp = Graph([range(r), lambda i, j: i != j and C[i, j] != 0])
    perms = []; seen = set()
    for g in Gp.automorphism_group():
        p = tuple(int(g(i)) for i in range(r))
        if p in seen: continue
        P = perm_to_matrix(p)
        if P * C * P.transpose() == C:
            seen.add(p); perms.append(p)
    return perms

def frac_key(v): return tuple(x - x.floor() for x in v)
def act_perm(x, p):
    r = len(p); y = [QQ(0)] * r
    for i in range(r): y[p[i]] = x[i]
    return tuple(z - z.floor() for z in y)

def check_variant(label, blocks, modes):
    C = block_diagonal_matrix([comp_matrix(t) for t in blocks])
    N = C.nrows()
    hlist = []
    for t, m in zip(blocks, modes):
        hlist.extend(comp_h(t, m))
    h = vector(QQ, hlist)
    assert len(h) == N
    assert all(x in ZZ for x in h * C), (label, h * C)
    assert all((2 * x) in ZZ for x in h)
    qh = (h * C * h) / 2
    assert qh in ZZ, (label, qh)
    k = next(i for i in range(N) if h[i] != 0)
    P = identity_matrix(QQ, N); P.set_row(k, h)
    Gq = P * C * P.transpose()
    assert all(x in ZZ for x in Gq.list())
    G = matrix(ZZ, Gq)
    assert G.is_positive_definite() and G.det() == 8
    DL = IntegralLattice(G).discriminant_group()
    assert DL.invariants() == (2, 2, 2)
    qc = Counter(QQ(x.q()) / 2 for x in DL)
    assert qc == Counter({QQ(0): 3, QQ(1)/4: 1, QQ(1)/2: 1, QQ(3)/4: 3})
    roots = QuadraticForm(ZZ, G).short_vector_list_up_to_length(2)[1]
    want = sum(comp_roots(t) for t in blocks)
    assert len(roots) == want, (label, len(roots), want)
    for r in roots:
        assert all(x in ZZ for x in vector(QQ, list(r)) * P)
    perms = graph_automorphisms(C)
    zero_tuple = tuple(QQ(0) for _ in range(N))
    hmod = frac_key(h)
    H = {zero_tuple, hmod}
    stab = sum(1 for p in perms if {act_perm(z, p) for z in H} == H)
    assert stab == 1, (label, len(perms), stab)
    W = prod(comp_W(t) for t in blocks)
    print('%-26s rank=%2d R=%-28s #roots=%4d |Out|=%d |Stab|=1 |W|=%-24d OK' %
          (label, N, '+'.join(t[0] for t in blocks), len(roots), len(perms), W))
    return G, h

def main():
    examples = [
        ('A_allD_6_16', [('A1',0),('D',6),('D',16)], ['gen','spinor','spinor']),
        ('A_allD_8_14', [('A1',0),('D',8),('D',14)], ['gen','spinor','spinor']),
        ('A_allD_10_12', [('A1',0),('D',10),('D',12)], ['gen','spinor','spinor']),
        ('B_E7_D6_D10', [('E7',0),('D',6),('D',10)], ['zero','spinor','spinor']),
        ('B_E7_D8_D16', [('E7',0),('D',8),('D',16)], ['zero','spinor','spinor']),
        ('B_E7_D12_D20', [('E7',0),('D',12),('D',20)], ['zero','spinor','spinor']),
        ('C_E7sq_D8_A1', [('E7',0),('E7',0),('D',8),('A1',0)], ['gen','zero','spinor','gen']),
        ('C_E7sq_D16_A1', [('E7',0),('E7',0),('D',16),('A1',0)], ['gen','zero','spinor','gen']),
        ('D_A1sq_E7_D14', [('A1',0),('A1',0),('E7',0),('D',14)], ['gen','zero','zero','spinor']),
        ('D_A1sq_E7_D22', [('A1',0),('A1',0),('E7',0),('D',22)], ['gen','zero','zero','spinor']),
        ('E8_added_main0', [('A1',0),('D',6),('D',8),('E8',0)], ['gen','spinor','spinor','zero']),
    ]
    out = []
    for label, blocks, modes in examples:
        G, h = check_variant(label, blocks, modes)
        out.append((label, blocks, modes, G, h))
    with open('variant_glue_examples.txt', 'w') as f:
        f.write('Exact certified examples of det-32 ADE variant families with full root lattice and trivial Out-stabilizer.\n\n')
        for label, blocks, modes, G, h in out:
            f.write('=== %s: %s ===\n' % (label, ' + '.join(t[0] for t in blocks)))
            f.write('modes: %s\n' % modes)
            f.write('glue h in simple-root coordinates: %s\n' % list(h))
            f.write('Gram matrix L basis (det 8, even positive definite):\n%s\n\n' % G)
    print('ALL VARIANT FAMILY EXAMPLES CERTIFIED')
    print('Wrote variant_glue_examples.txt')

main()
