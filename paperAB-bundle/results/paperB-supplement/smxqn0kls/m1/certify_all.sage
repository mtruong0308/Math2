# Master exact certificate for rank 2,6,10,14 even positive definite lattices
# of determinant 4 and discriminant forms A_1^2+ / A_1^2-.
# Run: sage certify_all.sage
from sage.all import *
from math import factorial
import sys

# ---------- basic matrices ----------
def cartan_D(n):
    M = matrix(ZZ, n, n, 0)
    for i in range(n): M[i,i] = 2
    for i in range(n-3): M[i,i+1] = M[i+1,i] = -1
    M[n-3,n-2] = M[n-2,n-3] = -1
    M[n-3,n-1] = M[n-1,n-3] = -1
    return M

def cartan_E8():
    return matrix(ZZ,[[2,-1,0,0,0,0,0,0],
                      [-1,2,-1,0,0,0,0,0],
                      [0,-1,2,-1,0,0,0,-1],
                      [0,0,-1,2,-1,0,0,0],
                      [0,0,0,-1,2,-1,0,0],
                      [0,0,0,0,-1,2,-1,0],
                      [0,0,0,0,0,-1,2,0],
                      [0,0,-1,0,0,0,0,2]])

def cartan_E7():
    return matrix(ZZ,[[2,-1,0,0,0,0,0],
                      [-1,2,-1,0,0,0,0],
                      [0,-1,2,-1,0,0,-1],
                      [0,0,-1,2,-1,0,0],
                      [0,0,0,-1,2,-1,0],
                      [0,0,0,0,-1,2,0],
                      [0,0,-1,0,0,0,2]])

A1 = matrix(ZZ,[[2]])
E8 = cartan_E8(); E7 = cartan_E7()

def D_involution(n):
    # simple roots as columns in standard R^n
    B = matrix(ZZ, n, n, 0)
    for i in range(n-1):
        B[i,i] = 1; B[i+1,i] = -1
    B[n-2,n-1] = 1; B[n-1,n-1] = 1
    G = B.transpose()*B
    assert G == cartan_D(n)
    S = diagonal_matrix(ZZ, [-1]+[1]*(n-1))
    A = matrix(ZZ, B.inverse()*S*B)
    return G, A

# ---------- explicit Gram matrices ----------
mats = {}
mat_inv = {}

G, A = D_involution(6);  mats['D6'] = G;  mat_inv['D6'] = A
G, A = D_involution(10); mats['D10'] = G; mat_inv['D10'] = A
G, A = D_involution(14); mats['D14'] = G; mat_inv['D14'] = A

G = block_diagonal_matrix([A1,A1]); mats['A1^2'] = G
mat_inv['A1^2'] = matrix(ZZ,[[0,1],[1,0]])

G = block_diagonal_matrix([E8,A1,A1]); mats['E8+A1^2'] = G
mat_inv['E8+A1^2'] = identity_matrix(ZZ,8).block_sum(matrix(ZZ,[[0,1],[1,0]]))

G = block_diagonal_matrix([E8,cartan_D(6)]); mats['E8+D6'] = G
mat_inv['E8+D6'] = identity_matrix(ZZ,8).block_sum(D_involution(6)[1])

G = block_diagonal_matrix([E7,E7]); mats['E7+E7'] = G
mat_inv['E7+E7'] = block_matrix(ZZ, [[0*identity_matrix(ZZ,7), identity_matrix(ZZ,7)],
                                     [identity_matrix(ZZ,7), 0*identity_matrix(ZZ,7)]])

# L12 = index-2 even overlattice of D12 + A1 + A1 glued by (s,1,1)
GD = cartan_D(12)
GR = block_diagonal_matrix([GD,A1,A1])
Ginv = GR.inverse()
w = vector(QQ, Ginv.column(11))          # lambda_12 (spinor fundamental weight)
w[12] += QQ(1)/2
w[13] += QQ(1)/2                         # + e/2 + f/2
assert (w*GR*w) == 4
assert all(2*x in ZZ for x in w)
B = matrix(QQ,14,14,0)
for i in range(12): B[i,i] = 1
B[12,12] = 1
B[13,:] = w                              # basis: alpha_1..alpha_12, e, w
GL = (B*GR*B.transpose()).change_ring(ZZ)
assert GL.det() == 4
mats['L12'] = GL
# tau_2: swap the two A1 factors, identity on D12; w is fixed
c = [int(2*x) for x in Ginv.column(11)]  # 2 lambda_12 in alpha-basis
M = identity_matrix(ZZ,14)
for i in range(12): M[i,12] = -c[i]
M[12,12] = -1
M[13,12] = 2
mat_inv['L12'] = M

# ---------- helpers ----------
def kernel_basis(G):
    K = G.change_ring(GF(2)).right_kernel()
    return [vector(ZZ,v) for v in K.basis()]

def qval(G,v):
    # q_L(v/2) = v^T G v / 8 mod 1 (valid for exponent-2 discriminant groups)
    x = QQ(v*G*v)/8
    return x - floor(x)

def aut_disc(G):
    B = kernel_basis(G)
    assert len(B)==2
    elems = {}
    seen = {}
    for a in range(2):
        for b in range(2):
            v = vector(ZZ, [ZZ(x)%2 for x in (a*B[0]+b*B[1])])
            seen[(a,b)] = v
            # identify coordinate pair in basis B
            elems[(a,b)] = (v, qval(G,v))
    # all GL_2(F_2) elements
    auts = []
    for a in range(2):
      for b in range(2):
        for c in range(2):
          for d in range(2):
            Mt = matrix(GF(2),[[a,b],[c,d]])
            if Mt.det()==0: continue
            ok = True
            for (i,j),(v,qv) in elems.items():
                wcoord = Mt*vector(GF(2),[i,j])
                wv = ZZ(wcoord[0])*B[0]+ZZ(wcoord[1])*B[1]
                if qval(G,wv) != qv:
                    ok = False; break
            if ok: auts.append(Mt)
    return B, elems, auts

def root_components(G):
    Q = QuadraticForm(ZZ,G)
    sv = Q.short_vector_list_up_to_length(2)
    roots = [vector(ZZ,v) for v in sv[1]]
    N = len(roots)
    if N==0: return [], []
    parent = list(range(N))
    def find(x):
        while parent[x]!=x:
            parent[x]=parent[parent[x]]; x=parent[x]
        return x
    def union(a,b):
        ra,rb=find(a),find(b)
        if ra!=rb: parent[rb]=ra
    Rmat = matrix(ZZ, roots)
    Inn = Rmat*G*Rmat.transpose()
    for i in range(N):
        for j in range(i+1,N):
            if Inn[i,j] != 0: union(i,j)
    comps = {}
    for i in range(N): comps.setdefault(find(i),[]).append(i)
    out = []
    for inds in comps.values():
        rk = Rmat[inds,:].rank()
        typ = None
        for k in range(1,20):
            if len(inds)==k*(k+1) and rk==k: typ=f'A{k}'
            if len(inds)==2*k*(k-1) and rk==k: typ=f'D{k}'
        if len(inds)==72 and rk==6: typ='E6'
        if len(inds)==126 and rk==7: typ='E7'
        if len(inds)==240 and rk==8: typ='E8'
        out.append((typ, rk, len(inds)))
    out.sort(key=lambda x:(-x[1], x[0] or ''))
    return roots, out

def check_involution(G, M):
    n = G.nrows()
    assert M.transpose()*G*M == G, 'M not an isometry'
    assert M*M == identity_matrix(ZZ,n), 'M not an involution'
    B = kernel_basis(G)
    elems = []
    for a in range(2):
        for b in range(2):
            v = vector(ZZ, [ZZ(x)%2 for x in (a*B[0]+b*B[1])])
            if tuple(v) not in elems:
                elems.append(tuple(v))
    perm = []
    nontriv = False
    for v in elems:
        w = tuple(ZZ(x)%2 for x in (M*vector(ZZ,v)))
        assert w in elems
        if w != v: nontriv = True
        perm.append((v,w))
    return nontriv, perm

# ---------- structural order formula ----------
W = {}
W['A1^2'] = 2*2                     # |W(A1)|=2 each
W['D6'] = 2**5 * factorial(6)
W['D10'] = 2**9 * factorial(10)
W['E8+A1^2'] = 696729600 * 4
W['D14'] = 2**13 * factorial(14)
W['E8+D6'] = 696729600 * (2**5 * factorial(6))
W['E7+E7'] = 2903040**2
W['L12'] = (2**11 * factorial(12)) * 4   # W(D12) x W(A1)^2

expected_roots = {
 'A1^2': [('A1',1,2),('A1',1,2)],
 'D6': [('D6',6,60)],
 'D10': [('D10',10,180)],
 'E8+A1^2': [('E8',8,240),('A1',1,2),('A1',1,2)],
 'D14': [('D14',14,364)],
 'E8+D6': [('E8',8,240),('D6',6,60)],
 'E7+E7': [('E7',7,126),('E7',7,126)],
 'L12': [('D12',12,264),('A1',1,2),('A1',1,2)],
}
expected_q = {
 'A1^2': [0, QQ(1)/4, QQ(1)/4, QQ(1)/2],
 'D6': [0, QQ(1)/2, QQ(3)/4, QQ(3)/4],
 'D10': [0, QQ(1)/4, QQ(1)/4, QQ(1)/2],
 'E8+A1^2': [0, QQ(1)/4, QQ(1)/4, QQ(1)/2],
 'D14': [0, QQ(1)/2, QQ(3)/4, QQ(3)/4],
 'E8+D6': [0, QQ(1)/2, QQ(3)/4, QQ(3)/4],
 'E7+E7': [0, QQ(1)/2, QQ(3)/4, QQ(3)/4],
 'L12': [0, QQ(1)/2, QQ(3)/4, QQ(3)/4],
}

print('='*78)
print('EXACT CERTIFICATE: rank 2,6,10,14 even positive definite det 4 lattices')
print('='*78)
print()
results = {}
for name in ['A1^2','D6','D10','E8+A1^2','D14','E8+D6','E7+E7','L12']:
    G = mats[name]; n = G.nrows()
    Q = QuadraticForm(ZZ,G)
    # basic lattice checks
    assert G.is_symmetric()
    assert G.det() == 4
    assert all(G[i,i] % 2 == 0 for i in range(n))
    assert G.is_positive_definite()
    # discriminant form
    B, elems, auts = aut_disc(G)
    qs = sorted([qv for (v,qv) in elems.values()])
    assert qs == sorted(expected_q[name]), (name, qs)
    assert len(auts) == 2, (name, len(auts))
    # roots
    roots, comps = root_components(G)
    comps_sorted = sorted(comps, key=lambda x:(x[0],x[1],x[2]))
    assert comps_sorted == sorted(expected_roots[name]), (name, comps_sorted)
    # group order
    aut_sage = Q.number_of_automorphisms()
    assert aut_sage == 2*W[name], (name, aut_sage, 2*W[name])
    # involution action
    nontriv, perm = check_involution(G, mat_inv[name])
    assert nontriv
    results[name] = dict(rank=n, det=G.det(), roots=comps, nroots=len(roots),
                         qs=qs, aut_disc=len(auts), aut=int(aut_sage),
                         W=int(W[name]), Osharp=int(aut_sage//2),
                         inv_nontriv=nontriv)

print('%-10s %4s %5s %-28s %-26s %12s %12s %12s' % (
    'Lattice','rank','det','root system (type, rank, #roots)','q_L values','|O(L)|','|O_#(L)|','|Aut(A_L)|'))
for name in ['A1^2','D6','D10','E8+A1^2','D14','E8+D6','E7+E7','L12']:
    r = results[name]
    rs = ' + '.join(f'{t}({rk},{nr})' for t,rk,nr in r['roots'])
    qstr = str(sorted(set(r['qs'])))
    print('%-10s %4d %5d %-28s %-26s %12d %12d %12d' % (
        name, r['rank'], r['det'], rs, qstr, r['aut'], r['Osharp'], r['aut_disc']))

print()
print('Discriminant-form value distributions (multiplicities):')
for name in ['A1^2','D6','D10','E8+A1^2','D14','E8+D6','E7+E7','L12']:
    print(' ', name, {str(x):results[name]['qs'].count(x) for x in sorted(set(results[name]['qs']))})

print()
print('Mass formula check (Conway-Sloane exact rational mass):')
groups = [('rank 2, A_1^2+', ['A1^2']),
          ('rank 6, A_1^2-', ['D6']),
          ('rank 10, A_1^2+', ['D10','E8+A1^2']),
          ('rank 14, A_1^2-', ['D14','E8+D6','E7+E7','L12'])]
for label, names in groups:
    Gseed = mats[names[0]]
    mass = QuadraticForm(ZZ,Gseed).conway_mass()
    total = sum(QQ(1)/QQ(results[nm]['aut']) for nm in names)
    print(f'  {label}: mass = {mass}')
    print(f'      sum over {len(names)} class(es) 1/|O(L)| = {total}   equality: {mass==total}')
    assert mass == total

print()
print('All assertions passed.')
