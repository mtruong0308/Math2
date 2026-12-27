"""Standalone exact verification of the candidate rank-18 lattice L with
A_L = A_1^2+ and Q = Aut(A_L,q_L) = C_2, pi surjective and non-split.
All arithmetic exact (Fractions + Sage for short-vector enumeration).
"""
from fractions import Fraction
from collections import Counter
import itertools, sys
from sage.all import matrix, ZZ, QQ, IntegralLattice, block_diagonal_matrix, vector

def cartan_A(n):
    M = matrix(ZZ, n, n, 0)
    for i in range(n):
        M[i,i] = 2
        if i+1 < n:
            M[i,i+1] = M[i+1,i] = -1
    return M

# ---------- basis of R = A9 + A9 ----------
G_R = block_diagonal_matrix([cartan_A(9), cartan_A(9)])
n = 18
print("G_R = block_diag(Cartan A9, Cartan A9): rank", n, "det", G_R.det())
assert G_R.det() == 100

# glue generator h in R^~ (coordinates in simple-root basis e_1..e_18)
h_frac = [Fraction(a,5) for a in [1,2,3,4,0, 1,2,3,4,2, 4,1,3,0, 2,4,1,3]]
# check count
assert len(h_frac) == 18
h = vector(QQ, [QQ(x.numerator)/QQ(x.denominator) for x in h_frac])

# 1. h in R^dual and isotropic
Gh = G_R * h
assert all(x.denominator() == 1 for x in Gh), Gh
q_h = (h.dot_product(Gh))/2
print("q_R(h) =", q_h, " (must be integer mod 1)")
assert q_h.denominator() == 1
# order of h mod R = 5
assert all((5*x).denominator() == 1 for x in h)
print("order of h in A_R = 5")

# check H = <h> is totally isotropic: q(kh)=k^2 q(h) in Z and b=0
for k in range(1,5):
    qk = (k*h).dot_product(G_R*(k*h))/2
    assert qk.denominator() == 1

# 2. basis B of L = R + Z h : columns h, e_2,...,e_18
# coordinates in the e-basis of R
Bcols = [vector(QQ, h)] + [vector(QQ, [1 if i==j else 0 for i in range(n)]) for j in range(1,n)]
B = matrix(QQ, n, n, lambda i,j: Bcols[j][i])
print("det B =", B.det(), "(=1/5 expected)")
assert B.det() == QQ(1)/5
G_L = B.transpose() * G_R * B
assert all(x.denominator() == 1 for x in G_L.list())
G_L = matrix(ZZ, G_L)
print("G_L =")
print(G_L)
print("det G_L =", G_L.det(), "positive definite:", G_L.is_positive_definite())
assert G_L.det() == 4
assert all(G_L[i,i] % 2 == 0 for i in range(n))
assert G_L == G_L.transpose()

# 3. discriminant group A_L = L^v/L via (1/4) Z^18 / Z^18
# x = y/4, y in Z^18, x in L^v iff G_L y /4 in Z^18, i.e. G_L y ≡ 0 mod 4.
# enumerate y in {0,1,2,3}^18 satisfying congruence -- but easier: use Sage disc group
L = IntegralLattice(G_L)
D = L.discriminant_group()
print("discriminant group invariants:", D.invariants())
assert list(D.invariants()) == [2,2]
# collect classes with lifts, compute q values independently in B-basis
classes = []
seen = set()
for x in D:
    v = x.lift()
    key = tuple(Fraction(int(v[i].numerator()), int(v[i].denominator())) % 1 for i in range(n))
    if key not in seen:
        seen.add(key)
        classes.append(key)
assert len(classes) == 4
print("number of discriminant classes:", len(classes))
def inner(a,b):
    s = Fraction(0)
    for i in range(n):
        if a[i]:
            for j in range(n):
                if b[j]:
                    s += a[i]*int(G_L[i,j])*b[j]
    return s
qvals = []
for c in classes:
    qc = Fraction(inner(c,c), 2)
    assert qc.denominator in (1,2,4)
    qvals.append(qc % 1)
print("q-values on A_L:", Counter(qvals))
assert Counter(qvals) == Counter({Fraction(0):1, Fraction(1,4):2, Fraction(1,2):1})
# group law table mod 1
def addmod(a,b):
    return tuple((a[i]+b[i]) % 1 for i in range(n))
idx = {c:i for i,c in enumerate(classes)}
addtab = [[idx[addmod(classes[i],classes[j])] for j in range(4)] for i in range(4)]
# exponent 2 check
assert all(addtab[i][i] == idx[tuple(Fraction(0) for _ in range(n))] for i in range(4))
# Aut(A_L,q) order by brute force over permutations of 4 elements
zero_i = idx[tuple(Fraction(0) for _ in range(n))]
auts = []
for perm in itertools.permutations(range(4)):
    if perm[zero_i] != zero_i: continue
    ok = True
    for i in range(4):
        if qvals[perm[i]] != qvals[i]: ok = False; break
        for j in range(4):
            if perm[addtab[i][j]] != addtab[perm[i]][perm[j]]: ok = False; break
        if not ok: break
    if ok: auts.append(perm)
print("|Aut(A_L,q_L)| =", len(auts), "elements:", auts)
assert len(auts) == 2

# 4. roots of L: exact Sage short_vectors
L = IntegralLattice(G_L)
sv = L.short_vectors(3)
print("short_vectors(3): lengths present:", [len(sv[k]) for k in range(len(sv))])
roots = sv[2]
print("number of vectors of squared norm 2:", len(roots))
assert len(roots) == 180
# Verify every listed norm-2 vector really has norm 2 via G_L and map to R-coset
def to_frac(x):
    return Fraction(int(x.numerator()), int(x.denominator()))
def vec_norm2(v):
    w = vector(QQ, list(v))
    return int(w.dot_product(G_L*w))
assert all(vec_norm2(v) == 2 for v in roots), [vec_norm2(v) for v in roots[:5]]
# R-cosets: x_e = B * v ; take fractional part
coset_counts = {}
for v in roots:
    vv = vector(QQ, list(v))
    xR = B * vv
    key = tuple(to_frac(x) % 1 for x in xR)
    kk = None
    for k in range(5):
        hk = tuple((to_frac(k*h[i])) % 1 for i in range(n))
        if key == hk:
            kk = k; break
    assert kk is not None, key
    coset_counts[kk] = coset_counts.get(kk, 0) + 1
print("roots by R-coset:", coset_counts)
assert coset_counts == {0: 180}
# Also check all vectors of norm <= 4 (short_vectors(5)): no nonzero vector in nontrivial coset has norm <= 2
sv5 = L.short_vectors(5)
print("short_vectors(5) lengths:", [len(x) for x in sv5])
coset_low = {}
for k in range(1,5):
    coset_low[k] = {}
for k in range(5):
    if k == 0: continue
    pass
# norms <=4 by coset
for norm in range(1,5):
    for v in sv5[norm]:
        vv = vector(QQ, list(v))
        xR = B * vv
        key = tuple(to_frac(x) % 1 for x in xR)
        kk = None
        for k2 in range(5):
            hk = tuple((to_frac(k2*h[i])) % 1 for i in range(n))
            if key == hk:
                kk = k2; break
        assert kk is not None
        if kk != 0:
            coset_low[kk][norm] = coset_low[kk].get(norm, 0) + 1
print("vectors of norm <=4 in nontrivial R-cosets:", coset_low)
print("VERIFY PART 1 OK")
