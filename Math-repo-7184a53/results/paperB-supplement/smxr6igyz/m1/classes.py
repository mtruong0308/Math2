#!/usr/bin/env sage
"""Build the 11 W(E8)-orbit representatives of index-4 sublattices L < E8,
compute Gram matrices, root counts, discriminant forms and Q=Aut(A_L,q_L).
Output: classes.json and classes.txt
"""
import json, time, itertools
from fractions import Fraction

G = matrix(ZZ, [
 [ 2, 0,-1, 0, 0, 0, 0, 0],
 [ 0, 2, 0,-1, 0, 0, 0, 0],
 [-1, 0, 2,-1, 0, 0, 0, 0],
 [ 0,-1,-1, 2,-1, 0, 0, 0],
 [ 0, 0, 0,-1, 2,-1, 0, 0],
 [ 0, 0, 0, 0,-1, 2,-1, 0],
 [ 0, 0, 0, 0, 0,-1, 2,-1],
 [ 0, 0, 0, 0, 0, 0,-1, 2],
])

def basis_V4(key):
    masks = list(key)[:2]  # two independent nonzero vectors
    us = [[(m >> j) & 1 for j in range(8)] for m in masks]
    # condition x^T G u == 0 mod 2  <=> rows u^T G
    M = matrix(ZZ, [[sum(G[i][j]*u[j] for j in range(8)) for i in range(8)] for u in us])
    K = M.change_ring(GF(2)).right_kernel_matrix()
    rows = [[ZZ(x) for x in r] for r in K.rows()]
    rows += [[2 if k == i else 0 for k in range(8)] for i in range(8)]
    H = matrix(ZZ, rows).hermite_form()
    B = matrix(ZZ, [r for r in H.rows() if any(r)])
    assert B.nrows() == 8 and abs(B.det()) == 4
    return B

def decode4(x):
    return [(x >> (2*i)) & 3 for i in range(8)]

def basis_C4(rep):
    v = decode4(rep)
    r = [sum(v[j]*G[j][i] for j in range(8)) for i in range(8)]  # v^T G
    R = Zmod(4)
    K = matrix(R, [r]).right_kernel_matrix()
    rows = [[ZZ(x.lift()) for x in row] for row in K.rows()]
    rows += [[4 if k == i else 0 for k in range(8)] for i in range(8)]
    H = matrix(ZZ, rows).hermite_form()
    B = matrix(ZZ, [row for row in H.rows() if any(row)])
    assert B.nrows() == 8 and abs(B.det()) == 4
    return B

def smith_data(Gram):
    """Return U,V,D with U*Gram*V = D diagonal, and the nontrivial invariant factors."""
    D, U, V = Gram.smith_form()
    dall = [ZZ(D[i][i]) for i in range(8)]
    assert all(x > 0 for x in dall)
    idx = [i for i in range(8) if dall[i] > 1]
    d = [dall[i] for i in idx]
    return D, U, V, d, idx

def quad_values(Gram):
    """Enumerate A_L = prod_i Z/d_i (nontrivial SNF blocks) in SNF coordinates.
    Returns d, list of (w, q mod 1 as Fraction), and M_inv."""
    D, U, V, d, idx = smith_data(Gram)
    M_inv = Gram.inverse()  # rational
    Uinv = U.inverse()
    k = len(d)
    vals = []
    for w in itertools.product(*[range(di) for di in d]):
        # y = U^{-1} w_full where w_full has w_i in nontrivial positions, 0 else
        y = vector(QQ, [sum(Uinv[i][idx[j]]*w[j] for j in range(k)) for i in range(8)])
        q = (y * M_inv * y) / 2
        q = q - q.floor()
        vals.append((w, q))
    return d, vals, M_inv

def aut_finite_quadratic(d, vals):
    """Brute force Aut(A,q) as permutations of the element list in SNF coordinates.
    Elements are tuples w; addition coordinatewise mod d_i."""
    k = len(d)
    elems = [w for w, q in vals]
    qmap = {w: q for w, q in vals}
    # index map
    idx = {w: i for i, w in enumerate(elems)}
    # generator indices
    gens = []
    for j in range(k):
        e = tuple(1 if i == j else 0 for i in range(k))
        gens.append(e)
    # enumerate images of generators
    auts = []
    for imgs in itertools.product(elems, repeat=k):
        # check relations d_j * e_j = 0
        ok = True
        for j in range(k):
            # d_j * img_j = 0
            s = tuple((d[j]*imgs[j][i]) % d[i] for i in range(k))
            if any(s):
                ok = False; break
        if not ok: continue
        # define map on all elements, check well-defined & bijective & q-preserving
        perm = []
        seen = set()
        for w in elems:
            img = tuple(sum(w[j]*imgs[j][i] for j in range(k)) % d[i] for i in range(k))
            if qmap[img] != qmap[w]:
                ok = False; break
            if img in seen:
                ok = False; break
            seen.add(img)
            perm.append(img)
        if ok and len(seen) == len(elems):
            auts.append((imgs, tuple(perm)))
    return auts, idx, elems

def group_structure_from_perms(perms, n):
    """Return order and element orders multiset, using GAP if available."""
    from sage.libs.gap.libgap import libgap
    gens = []
    for p in perms:
        g = libgap.PermList([int(i+1) for i in p])
        gens.append(g)
    if not gens:
        return 1, {}, None
    grp = libgap.Group(gens)
    order = int(grp.Size())
    # element orders distribution via conjugacy classes? For small groups just compute from GAP
    try:
        elorders = {}
        els = grp.Elements()
        for e in els:
            o = int(libgap.Order(e))
            elorders[o] = elorders.get(o, 0) + 1
    except Exception:
        elorders = None
    # identify small group
    sid = None
    try:
        if order < 2000:
            L = libgap.StructureDescription(grp)
            sid = str(L)
    except Exception:
        pass
    return order, elorders, sid

def root_count(Gram):
    L = IntegralLattice(Gram)
    # short_vectors(2) in Sage for IntegralLattice: returns vectors of norm <= 2 or norm exactly?
    try:
        sv = L.short_vectors(2)
        return len(sv)
    except Exception as e:
        return str(e)

orbits = json.load(open("orbits.json"))
rep_list = []
for d in orbits["V4"]:
    rep_list.append(("V4", tuple(d["rep"]), d["size"]))
for d in orbits["C4"]:
    rep_list.append(("C4", d["rep"], d["size"]))

out = []
t0 = time.time()
for typ, rep, osize in rep_list:
    t1 = time.time()
    B = basis_V4(rep) if typ == "V4" else basis_C4(rep)
    GL = B * G * B.transpose()
    assert GL.det() == 16
    assert all(GL[i][i] % 2 == 0 for i in range(8))
    d, vals, M_inv = quad_values(GL)
    auts, idx, elems = aut_finite_quadratic(d, vals)
    perms = []
    for imgs, perm in auts:
        perms.append([idx[x] for x in perm])
    order, elorders, sid = group_structure_from_perms(perms, len(elems))
    # q-value multiplicities
    mult = {}
    for w, q in vals:
        key = str(q)
        mult[key] = mult.get(key, 0) + 1
    rec = {
        "type": typ, "rep": list(rep) if typ == "V4" else rep,
        "orbit_size_W": osize,
        "B": [[int(x) for x in row] for row in B.rows()],
        "GL": [[int(GL[i][j]) for j in range(8)] for i in range(8)],
        "invariants": [int(x) for x in d],
        "q_multiplicities": mult,
        "Q_order": order,
        "Q_element_orders": {str(k): int(v) for k, v in elorders.items()} if elorders else None,
        "Q_structure": sid,
        "n_auts": len(auts),
        "seconds": float(round(float(time.time()-t1), 2)),
    }
    out.append(rec)
    print(typ, rep, "orbit", osize, "inv", d, "Q", order, sid, elorders, "qmult", mult, "time", rec["seconds"], flush=True)
    with open("classes.json", "w") as f:
        json.dump(out, f, indent=1)
print("total time", time.time()-t0)
