from sage.all import *
from fractions import Fraction

def cartan_D(n):
    M = matrix(ZZ, n, n, 0)
    for i in range(n): M[i,i] = 2
    for i in range(n-3): M[i,i+1] = M[i+1,i] = -1
    M[n-3,n-2] = M[n-2,n-3] = -1
    M[n-3,n-1] = M[n-1,n-3] = -1
    return M

E8 = matrix(ZZ,[[2,-1,0,0,0,0,0,0],[-1,2,-1,0,0,0,0,0],[0,-1,2,-1,0,0,0,-1],[0,0,-1,2,-1,0,0,0],[0,0,0,-1,2,-1,0,0],[0,0,0,0,-1,2,-1,0],[0,0,0,0,0,-1,2,0],[0,0,-1,0,0,0,0,2]])
E7 = matrix(ZZ,[[2,-1,0,0,0,0,0],[-1,2,-1,0,0,0,0],[0,-1,2,-1,0,0,-1],[0,0,-1,2,-1,0,0],[0,0,0,-1,2,-1,0],[0,0,0,0,-1,2,0],[0,0,-1,0,0,0,2]])
A1 = matrix(ZZ,[[2]])

def D_involution(n):
    # simple roots columns in standard coords
    B = matrix(ZZ, n, n, 0)
    for i in range(n-1):
        B[i,i] = 1
        B[i+1,i] = -1
    # alpha_n = e_{n-1}+e_n (0-index n-2, n-1)
    B[n-2,n-1] = 1
    B[n-1,n-1] = 1
    G = B.transpose()*B
    assert G == cartan_D(n), (n, G-cartan_D(n))
    S = diagonal_matrix(ZZ, [-1]+[1]*(n-1))
    A = B.inverse()*S*B
    A = matrix(ZZ, A)
    assert A.transpose()*G*A == G
    assert A*A == identity_matrix(ZZ,n)
    return G, A

def disc_kernel(G):
    F = GF(2)
    Gm = G.change_ring(F)
    K = Gm.right_kernel()
    basis = [vector(ZZ, v) for v in K.basis()]
    elems = []
    # span over F2
    d = len(basis)
    for mask in range(1<<d):
        v = vector(ZZ, [0]*G.nrows())
        for j in range(d):
            if (mask>>j)&1:
                v += basis[j]
        v = vector(ZZ, [x%2 for x in v])
        elems.append(v)
    # dedup
    elems = sorted(set(tuple(v) for v in elems))
    return [vector(ZZ,v) for v in elems]

def qval(G, v):
    # q(v/2) = v^T G v /8 mod 1
    num = (v * G * v)
    return (QQ(num)/8) - floor(QQ(num)/8)

def check_action(G, M):
    assert M.transpose()*G*M == G, 'not isometry'
    assert M*M == identity_matrix(ZZ,G.nrows()), 'not involution'
    elems = disc_kernel(G)
    assert len(elems)==4, (G.det(), len(elems))
    qs = sorted([qval(G,v) for v in elems])
    act = []
    nontriv = False
    for v in elems:
        w = vector(ZZ, [x%2 for x in (M*v)])
        assert tuple(w) in [tuple(e) for e in elems], 'not preserving dual quotient'
        if w != v: nontriv = True
        act.append((tuple(v),tuple(w)))
    return qs, nontriv, act

# build classes
classes = {}
G,A = D_involution(6); classes['D6']=(G,A)
G,A = D_involution(10); classes['D10']=(G,A)
G,A = D_involution(14); classes['D14']=(G,A)
# A1^2
G = block_diagonal_matrix([A1,A1]); classes['A1^2']=(G, matrix(ZZ,[[0,1],[1,0]]))
# E8+A1^2
G = block_diagonal_matrix([E8,A1,A1])
M = identity_matrix(ZZ,8).block_sum(matrix(ZZ,[[0,1],[1,0]]))
classes['E8+A1^2']=(G,M)
# E8+D6
G6,A6 = D_involution(6)
G = block_diagonal_matrix([E8,G6])
M = identity_matrix(ZZ,8).block_sum(A6)
classes['E8+D6']=(G,M)
# E7+E7
G = block_diagonal_matrix([E7,E7])
M = block_matrix(ZZ, [[0*identity_matrix(ZZ,7), identity_matrix(ZZ,7)],[identity_matrix(ZZ,7),0*identity_matrix(ZZ,7)]])
classes['E7+E7']=(G,M)
# L12
GD = cartan_D(12)
GR = block_diagonal_matrix([GD,A1,A1])
Ginv = GR.inverse()
w = vector(QQ, Ginv.column(11)); w[12]+=QQ(1)/2; w[13]+=QQ(1)/2
B = matrix(QQ,14,14,0)
for i in range(12): B[i,i]=1
B[12,12]=1
B[13,:]=w
GL = (B*GR*B.transpose()).change_ring(ZZ)
# tau2 in L basis: alpha_i fixed, e -> f = 2w - 2lambda12 - e, w fixed
c = [int(2*x) for x in Ginv.column(11)]  # 2 lambda12 coords in alpha basis
print('c',c)
M = identity_matrix(ZZ,14)
# column 12 (e, index12) image = -c_i alpha_i - e + 2w
for i in range(12):
    M[i,12] = -c[i]
M[12,12] = -1
M[13,12] = 2
# w fixed; alpha fixed; already identity
classes['L12']=(GL,M)

for name,(G,M) in classes.items():
    qs, nontriv, act = check_action(G,M)
    Q=QuadraticForm(ZZ,G)
    print(name, 'rank',G.nrows(),'det',G.det(),'roots?', 'qvals',qs, 'inv_nontriv',nontriv, 'aut', Q.number_of_automorphisms())
    if not nontriv: print('  ACT',act)
