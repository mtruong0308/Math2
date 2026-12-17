#!/usr/bin/env sage
"""For each of the 11 W(E8)-orbit representatives L < E8 (index 4):
  - compute O(L) via Sage IntegralLattice.automorphisms() (exact),
  - compute A_L, q_L, Q=Aut(A_L,q_L) explicitly,
  - compute the image pi(O(L)) <= Q and whether pi is surjective,
  - save generators of O(L) (as matrices in L-basis), the action on A_L,
    Q as permutation group, and the image.
Output: autos.json, autos.out
"""
import json, itertools, time
from fractions import Fraction

cl = json.load(open("classes.json"))

def snf_data(Gram):
    D, U, V = Gram.smith_form()
    assert U * Gram * V == D
    dall = [ZZ(D[i][i]) for i in range(8)]
    idx = [i for i in range(8) if dall[i] > 1]
    d = [dall[i] for i in idx]
    return D, U, V, d, idx

def q_values(Gram, D, U, V, d, idx):
    k = len(d)
    vals = []
    for w in itertools.product(*[range(di) for di in d]):
        # x = V D^{-1} w  (column convention for dual vectors)
        x = vector(QQ, [sum(V[i][idx[j]] * w[j] / d[j] for j in range(k)) for i in range(8)])
        q = (x * Gram * x) / 2
        q = q - q.floor()
        vals.append((w, q))
    return vals

def aut_finite_quadratic(d, vals):
    elems = [w for w, q in vals]
    qmap = {w: q for w, q in vals}
    nd = len(d)
    auts = []  # (imgs tuple of k elements, permutation as tuple of indices)
    idxmap = {w: i for i, w in enumerate(elems)}
    for imgs in itertools.product(elems, repeat=nd):
        ok = True
        for j in range(nd):
            s = tuple((d[j] * imgs[j][i]) % d[i] for i in range(nd))
            if any(s):
                ok = False; break
        if not ok: continue
        perm = []
        seen = set()
        for w in elems:
            img = tuple(sum(w[j] * imgs[j][i] for j in range(nd)) % d[i] for i in range(nd))
            if qmap[img] != qmap[w]:
                ok = False; break
            if img in seen:
                ok = False; break
            seen.add(img)
            perm.append(idxmap[img])
        if ok and len(seen) == len(elems):
            auts.append((imgs, tuple(perm)))
    return auts, elems, idxmap, qmap

def compose(p, q):
    # p after q: i -> p[q[i]]
    return tuple(p[q[i]] for i in range(len(p)))

def group_closure(gens_perms, n):
    ident = tuple(range(n))
    elems = {ident}
    frontier = [ident]
    while frontier:
        new = []
        for x in frontier:
            for g in gens_perms:
                y = compose(g, x)
                if y not in elems:
                    elems.add(y); new.append(y)
        frontier = new
    return elems

def perms_to_gap(perms, n):
    from sage.libs.gap.libgap import libgap
    return [libgap.PermList([int(i+1) for i in p]) for p in perms]

def group_desc_gap(gens_perms, n):
    from sage.libs.gap.libgap import libgap
    if not gens_perms:
        return 1, None
    G = libgap.Group(perms_to_gap(gens_perms, n))
    order = int(G.Size())
    sid = None
    try:
        if order < 5000:
            sid = str(libgap.StructureDescription(G))
    except Exception:
        sid = None
    elorders = None
    try:
        if order < 5000:
            elorders = {}
            for e in G.Elements():
                o = int(libgap.Order(e))
                elorders[o] = elorders.get(o, 0) + 1
    except Exception:
        pass
    return order, (sid, elorders)

def action_on_A_from_matrix(M, Gram, U, V, d, idx):
    """M is 8x8 integer with M Gram M^T = Gram (row convention: rows are images,
    equivalently column action x -> M^T x).  Returns the action on A_L coordinates
    w in prod Z/d_i (column convention, x = Gram^{-1} U^{-1} w = V D^{-1} w)."""
    # w' = T w, T = U Gram M^T Gram^{-1} U^{-1}
    T = U * Gram * M.transpose() * Gram.inverse() * U.inverse()
    assert all(x.denominator() == 1 for x in T.list())
    T = matrix(ZZ, T)
    k = len(d)
    Tsub = matrix(ZZ, k, k, [T[idx[i]][idx[j]] for i in range(k) for j in range(k)])
    def act(w):
        return tuple(sum(Tsub[i][j] * w[j] for j in range(k)) % d[i] for i in range(k))
    return act

out = []
t0 = time.time()
for rec in cl:
    t1 = time.time()
    GL = matrix(ZZ, rec["GL"])
    L = IntegralLattice(GL)
    D, U, V, d, idx = snf_data(GL)
    vals = q_values(GL, D, U, V, d, idx)
    elems = [w for w, q in vals]
    qmap = {w: q for w, q in vals}
    idxmap = {w: i for i, w in enumerate(elems)}
    auts, _, _, _ = aut_finite_quadratic(d, vals)
    Q_perms = [perm for imgs, perm in auts]
    Q_order = len(Q_perms)
    # sanity: closure equals auts
    assert len(group_closure(Q_perms, len(elems))) == Q_order
    # automorphisms of L
    t_aut = time.time()
    A = L.automorphisms()
    aut_order = int(A.order())
    gens = [matrix(ZZ, g) for g in A.gens()]
    # verify each generator is an isometry
    for M in gens:
        assert M * GL * M.transpose() == GL
    # action on A_L (permutations in the canonical element ordering elems)
    act_perms = []
    for M in gens:
        act = action_on_A_from_matrix(M, GL, U, V, d, idx)
        perm = []
        for w in elems:
            img = act(w)
            perm.append(idxmap[img])
        # verify q-preservation
        for i, w in enumerate(elems):
            assert qmap[elems[perm[i]]] == qmap[w]
        act_perms.append(tuple(perm))
    im_elems = group_closure(act_perms, len(elems))
    im_order = len(im_elems)
    surj = (im_order == Q_order)
    # Q structure
    Qord2, Qdesc = group_desc_gap(Q_perms, len(elems))
    assert Qord2 == Q_order
    # kernel order
    N_order = aut_order // im_order
    rec2 = dict(rec)
    rec2.update({
        "aut_order": aut_order,
        "aut_ngens": len(gens),
        "aut_gens": [[[int(M[i][j]) for j in range(8)] for i in range(8)] for M in gens],
        "Q_order": Q_order,
        "Q_structure": Qdesc[0] if Qdesc else None,
        "Q_element_orders": {str(k): int(v) for k, v in Qdesc[1].items()} if Qdesc and Qdesc[1] else None,
        "image_order": im_order,
        "surjective": bool(surj),
        "N_order": N_order,
        "act_perms": [list(p) for p in act_perms],
        "aut_seconds": float(round(float(time.time()-t_aut), 2)),
        "seconds": float(round(float(time.time()-t1), 2)),
        "q_values": [[list(w), str(q)] for w, q in vals],
    })
    out.append(rec2)
    print(rec["type"], rec["rep"], "|O(L)|=", aut_order, "Q=", Q_order,
          rec2["Q_structure"], "image=", im_order, "surj=", surj,
          "N=", N_order, "aut_time=", rec2["aut_seconds"], flush=True)
    with open("autos.json", "w") as f:
        json.dump(out, f, indent=1)

print("total", time.time() - t0)
