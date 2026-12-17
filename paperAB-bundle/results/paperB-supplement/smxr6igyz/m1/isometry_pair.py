#!/usr/bin/env sage
"""Find an explicit integral isometry between the two W(E8)-orbits with the same
theta series: V4 rep [1,6,7] and C4 rep 22 (both root system A7).
Outputs the matrix Q with Q*GL2*Q^T = GL1 (or its inverse) and verifies it.
"""
import json, itertools
from collections import defaultdict

cl = json.load(open("classes.json"))
recs = {}
for r in cl:
    key = (r["type"], tuple(r["rep"]) if isinstance(r["rep"], list) else r["rep"])
    recs[key] = r

rec1 = recs[("V4", (1,6,7))]
rec2 = recs[("C4", 22)]
G1 = matrix(ZZ, rec1["GL"])
G2 = matrix(ZZ, rec2["GL"])

def short_basis(Gram, bound):
    L = IntegralLattice(Gram)
    sv = L.short_vectors(bound)
    vecs = []
    for k in range(len(sv)):
        for v in sv[k]:
            vecs.append((QQ(k), vector(ZZ, v)))
    vecs.sort(key=lambda t: (t[0], tuple(t[1])))
    basis = []
    for norm, v in vecs:
        cand = matrix(QQ, basis + [v])
        if cand.rank() > len(basis):
            basis.append(v)
            if len(basis) == 8:
                break
    assert len(basis) == 8
    U = matrix(ZZ, basis)
    return U, U * Gram * U.transpose()

# Find a small basis of L2
bound = 4
while True:
    try:
        U, Gt = short_basis(G2, bound)
        maxdiag = max(Gt[i][i] for i in range(8))
        if maxdiag < bound:
            break
    except AssertionError:
        pass
    bound += 1
print("target Gram Gt:", Gt)
print("maxdiag", maxdiag, "det U", U.det())

# enumerate vectors of L1 up to maxdiag
L1 = IntegralLattice(G1)
sv1 = L1.short_vectors(maxdiag + 1)
by_norm = defaultdict(list)
for k in range(len(sv1)):
    for v in sv1[k]:
        by_norm[ZZ(k)].append(vector(ZZ, v))
print("L1 vector counts:", {str(k): len(v) for k, v in sorted(by_norm.items())})

# backtracking
chosen = []
def search(i):
    if i == 8:
        return True
    ni = Gt[i][i]
    for v in by_norm.get(ni, []):
        ok = True
        for j in range(i):
            ip = v * G1 * chosen[j]
            if ip != Gt[i][j]:
                ok = False; break
        if ok:
            chosen.append(v)
            if search(i+1):
                return True
            chosen.pop()
    return False

assert search(0)
P = matrix(ZZ, chosen)
print("P G1 P^T == Gt:", P * G1 * P.transpose() == Gt)
Qmat = U.inverse() * P  # maps L2 coords -> L1 coords
assert all(x.denominator() == 1 for x in Qmat.list())
Qmat = matrix(ZZ, Qmat)
# Check Qmat * G1? If z = x Qmat in L1 coords, want z G1 z'^T = x G2 x'^T
# => Qmat G1 Qmat^T = G2? Wait x Qmat G1 Qmat^T y^T = x G2 y^T => Qmat G1 Qmat^T = G2.
print("Q G1 Q^T == G2:", Qmat * G1 * Qmat.transpose() == G2)
print("Q^{-1} G2 Q^{-T} == G1:", Qmat.inverse() * G2 * Qmat.inverse().transpose() == G1)
print("det Q", Qmat.det(), "det U", U.det())
print("Q =", Qmat)
json.dump({"Q": [[int(x) for x in row] for row in Qmat.rows()],
           "U": [[int(x) for x in row] for row in U.rows()],
           "P": [[int(x) for x in row] for row in P.rows()],
           "Gt": [[int(x) for x in row] for row in Gt.rows()]}, open("isometry_pair.json","w"), indent=1)
