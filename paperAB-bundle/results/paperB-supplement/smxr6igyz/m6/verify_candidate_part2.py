"""Part 2: Out(R), stabilizer S of H, action on A_L and non-splitting certificate."""
from fractions import Fraction
from collections import Counter
import itertools
from sage.all import matrix, ZZ, QQ, IntegralLattice, block_diagonal_matrix, vector, identity_matrix

def cartan_A(n):
    M = matrix(ZZ, n, n, 0)
    for i in range(n):
        M[i,i] = 2
        if i+1 < n:
            M[i,i+1] = M[i+1,i] = -1
    return M

G_R = block_diagonal_matrix([cartan_A(9), cartan_A(9)])
n = 18
h_frac = [Fraction(a,5) for a in [1,2,3,4,0, 1,2,3,4,2, 4,1,3,0, 2,4,1,3]]
h = vector(QQ, [QQ(x.numerator)/QQ(x.denominator) for x in h_frac])
Bcols = [vector(QQ, h)] + [vector(QQ, [1 if i==j else 0 for i in range(n)]) for j in range(1,n)]
B = matrix(QQ, n, n, lambda i,j: Bcols[j][i])
Binv = B.inverse()
G_L = matrix(ZZ, B.transpose() * G_R * B)
assert G_L.det() == 4

def perm_matrix(perm):
    # action e_j -> e_{perm[j]}; matrix P with P[perm[j], j] = 1
    P = matrix(ZZ, n, n, 0)
    for j in range(n):
        P[perm[j], j] = 1
    return P

# generators of Out(R): reverse first A9, reverse second A9, swap the two factors
r1 = tuple(list(reversed(range(9))) + list(range(9,18)))
r2 = tuple(list(range(9)) + [9 + (8 - i) for i in range(9)])
sw = tuple(list(range(9,18)) + list(range(9)))
print("r1 =", r1)
print("r2 =", r2)
print("sw =", sw)
for name,p in [('r1',r1),('r2',r2),('sw',sw)]:
    P = perm_matrix(p)
    assert P.transpose()*G_R*P == G_R, name
    print(name, "perm order:", end=' ')
    # order
    cur = p; o = 1
    while cur != tuple(range(n)):
        cur = tuple(p[cur[i]] for i in range(n)); o += 1
    print(o)

def compose(p,q):  # p o q : e_j -> e_{p[q[j]]}
    return tuple(p[q[j]] for j in range(n))

ident = tuple(range(n))
group = {ident}
frontier = [ident]
gens = [r1,r2,sw]
while frontier:
    cur = []
    for g in frontier:
        for p in gens:
            hh = compose(g,p)
            if hh not in group:
                group.add(hh); cur.append(hh)
    frontier = cur
group = sorted(group)
print("|Out(R)| =", len(group))
assert len(group) == 8

def order_perm(p):
    cur = p; o = 1
    while cur != ident:
        cur = compose(p,cur); o += 1
    return o

# Test whether phi stabilizes H = <h> in A_R = R^v/R
def class_in_H(x):
    # x is vector of QQ coords in e-basis (an element of R^v); check x mod R in {k h mod R}
    for k in range(5):
        diff = x - k*h
        if all(diff[i].denominator() == 1 for i in range(n)):
            return k
    return None

S = []
for p in group:
    P = perm_matrix(p)
    x = P * h
    k = class_in_H(x)
    if k is not None:
        S.append((p, k))
print("Stabilizer S = Stab_{Out(R)}(H), size", len(S))
orders_in_S = Counter()
for p,k in S:
    o = order_perm(p)
    orders_in_S[o] += 1
    print("  perm", p, "order", o, "phi(h) = ", k, "*h mod R")
print("orders in S:", dict(orders_in_S))
assert len(S) == 4 and orders_in_S == Counter({1:1, 2:1, 4:2})

# Action of S on A_L = L^v/L; use Sage discriminant group classes in B-coordinates
L = IntegralLattice(G_L)
D = L.discriminant_group()
classes = []
seen = set()
for x in D:
    v = x.lift()
    key = tuple(Fraction(int(v[i].numerator()), int(v[i].denominator())) % 1 for i in range(n))
    if key not in seen:
        seen.add(key); classes.append(key)
assert len(classes) == 4
# canonical order: zero first
zero = tuple(Fraction(0) for _ in range(n))
classes.sort(key=lambda c: (c != zero, c))
print("A_L classes in B-coordinates:")
for i,c in enumerate(classes): print("  ", i, c)

def act_on_class(c, P):
    # c is B-coordinates of x in L^v; x_e = B*c ; phi(x) = P*x_e = P*B*c ; B-coords = Binv*P*B*c
    cvec = vector(QQ, [QQ(x.numerator)/QQ(x.denominator) for x in c])
    M = Binv * P * B
    assert all(x.denominator() == 1 for x in M.list()), "phi does not preserve L"
    y = M * cvec
    key = tuple(Fraction(int(y[i].numerator()), int(y[i].denominator())) % 1 for i in range(n))
    return key

action_records = []
for p,k in S:
    P = perm_matrix(p)
    M = Binv * P * B
    assert all(x.denominator() == 1 for x in M.list())
    M = matrix(ZZ, M)
    assert M.transpose()*G_L*M == G_L
    permA = []
    for c in classes:
        key = act_on_class(c, P)
        permA.append(classes.index(key))
    o = order_perm(p)
    # verify permutation is identity or nontrivial
    print("S element order", o, "perm on A_L:", permA, "phi(h)=", k)
    action_records.append(dict(perm=p, order=o, phi_h=k, action=tuple(permA), M=M))
# identify involutions and order4
for rec in action_records:
    if rec['order'] == 2:
        print("unique involution in S acts on A_L by", rec['action'])
        assert rec['action'] == tuple(range(4)), "involution must act trivially"
    if rec['order'] == 4:
        assert rec['action'] != tuple(range(4)), "order 4 must act nontrivially"
# show the unique nontrivial action
nontriv = [rec['action'] for rec in action_records if rec['action'] != tuple(range(4))]
assert len(set(nontriv)) == 1
print("nontrivial action on A_L:", nontriv[0])

# explicit matrix of an order-4 element acting on L and on A_L
rec4 = next(rec for rec in action_records if rec['order'] == 4)
M4 = rec4['M']
print("Explicit order-4 outer automorphism matrix M4 in L-basis:")
print(M4)
print("M4^2? equals involution matrix; check M4^4=I, M4^2 != I:")
print("M4^2 =")
print(M4**2)
assert M4**4 == identity_matrix(ZZ, n)
assert M4**2 != identity_matrix(ZZ, n)
# verify integrality and isometry
assert M4.transpose()*G_L*M4 == G_L
print("M4 is an integral isometry of L; det(M4) =", M4.det())

# Also explicit involution matrix from S (acts trivially on A_L)
rec2 = next(rec for rec in action_records if rec['order'] == 2)
print("Explicit involution M2 in L-basis (acts trivially on A_L):")
print(rec2['M'])
assert rec2['M']**2 == identity_matrix(ZZ, n)

# compute |W(R)|, |O(L)|, |O_#(L)|
from math import factorial
wA9 = factorial(10)
wR = wA9*wA9
print("|W(R)| =", wR, "= (10!)^2")
print("|O(L)| = |W(R)|*|S| =", wR*4)
print("|O_#(L)| = |O(L)|/2 =", wR*2)

# Check determinant of M4
print("det M4 =", M4.det())
print("PART 2 OK")
