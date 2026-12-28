#!/usr/bin/env sage
"""Complete analysis of W(E8)-orbits on index-2 and index-3 sublattices of E8.
For each orbit rep: Gram matrix, roots, theta coefficients, A_L, Q, |O(L)|,
image pi(O(L)), surjectivity, splitting and complement class counts.
Output: idx23.json, idx23.out
"""
import json, itertools, time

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

def basis_kernel_modp(v, p):
    # v mod p nonzero; L = {x in Z^8 : (x,v) = x^T G v = 0 mod p}
    r = [sum(G[j][i]*v[j] for j in range(8)) for i in range(8)]  # (Gv)^T
    K = matrix(GF(p), [r]).right_kernel_matrix() if p.is_prime() else None
    # K is over GF(p)
    rows = [[ZZ(int(x)) for x in row] for row in K.rows()]
    rows += [[p if k == i else 0 for k in range(8)] for i in range(8)]
    H = matrix(ZZ, rows).hermite_form()
    B = matrix(ZZ, [row for row in H.rows() if any(row)])
    assert B.nrows() == 8 and abs(B.det()) == p*p
    return B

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
        x = vector(QQ, [sum(V[i][idx[j]] * w[j] / d[j] for j in range(k)) for i in range(8)])
        q = (x * Gram * x) / 2
        q = q - q.floor()
        vals.append((w, q))
    return vals

def aut_finite_quadratic(d, vals):
    elems = [w for w, q in vals]
    qmap = {w: q for w, q in vals}
    nd = len(d)
    auts = []
    idxmap = {w: i for i, w in enumerate(elems)}
    for imgs in itertools.product(elems, repeat=nd):
        ok = True
        for j in range(nd):
            s = tuple((d[j] * imgs[j][i]) % d[i] for i in range(nd))
            if any(s):
                ok = False; break
        if not ok: continue
        perm = []; seen = set()
        for w in elems:
            img = tuple(sum(w[j] * imgs[j][i] for j in range(nd)) % d[i] for i in range(nd))
            if qmap[img] != qmap[w] or img in seen:
                ok = False; break
            seen.add(img); perm.append(idxmap[img])
        if ok and len(seen) == len(elems):
            auts.append(tuple(perm))
    return auts, elems, idxmap, qmap

def perm_closure(gens, n):
    ident = tuple(range(n)); elems = {ident}; frontier = [ident]
    while frontier:
        new = []
        for x in frontier:
            for g in gens:
                y = tuple(g[x[i]] for i in range(n))
                if y not in elems:
                    elems.add(y); new.append(y)
        frontier = new
    return elems

def action_on_A(M, Gram, U, V, d, idx):
    T = U * Gram * M.transpose() * Gram.inverse() * U.inverse()
    assert all(x.denominator() == 1 for x in T.list())
    T = matrix(ZZ, T); k = len(d)
    Tsub = matrix(ZZ, k, k, [T[idx[i]][idx[j]] for i in range(k) for j in range(k)])
    return lambda w: tuple(sum(Tsub[i][j] * w[j] for j in range(k)) % d[i] for i in range(k))

from sage.libs.gap.libgap import libgap

out = []
for p in [2, 3]:
    reps = json.load(open("orbits_idx%d.json" % p))
    for rep, osize in reps:
        t1 = time.time()
        v = [int(x) % p for x in rep]
        B = basis_kernel_modp(v, ZZ(p))
        GL = B * G * B.transpose()
        assert GL.det() == p*p, GL.det()
        L = IntegralLattice(GL)
        sv = L.short_vectors(13)
        theta = [len(sv[k]) for k in range(0, 13, 2)]
        # root system type via roots
        roots = [vector(ZZ, z) for z in sv[2]]
        # root lattice rank
        rk = matrix(QQ, [list(z) for z in roots]).rank() if roots else 0
        # components by inner product graph in L-basis
        n = len(roots)
        par = list(range(n))
        def find(a):
            while par[a] != a:
                par[a] = par[par[a]]; a = par[a]
            return a
        def union(a,b):
            ra,rb=find(a),find(b)
            if ra!=rb: par[ra]=rb
        for i in range(n):
            for j in range(i+1,n):
                if roots[i] * GL * roots[j] != 0:
                    union(i,j)
        from collections import Counter
        comp_sizes = sorted(Counter(find(i) for i in range(n)).values(), reverse=True)
        # classify by root count and rank per component: use standard counts
        D, U, V, d, idx = snf_data(GL)
        vals = q_values(GL, D, U, V, d, idx)
        Q_perms, elems, idxmap, qmap = aut_finite_quadratic(d, vals)
        Q_order = len(Q_perms)
        # Q structure
        Qgap = libgap.Group([libgap.PermList([int(i+1) for i in p]) for p in Q_perms]) if Q_perms else None
        Qsid = str(libgap.StructureDescription(Qgap)) if Qgap is not None else "1"
        Qid = str(libgap.IdGroup(Qgap)) if Qgap is not None else "[1,1]"
        # automorphisms of L
        A = L.automorphisms()
        aut_order = int(A.order())
        gens = [matrix(ZZ, g) for g in A.gens()]
        for M in gens:
            assert M * GL * M.transpose() == GL
        act_perms = []
        for M in gens:
            act = action_on_A(M, GL, U, V, d, idx)
            perm = []
            for w in elems:
                img = act(w)
                perm.append(idxmap[img])
            for i, w in enumerate(elems):
                assert qmap[elems[perm[i]]] == qmap[w]
            act_perms.append(tuple(perm))
        im_order = len(perm_closure(act_perms, len(elems)))
        surj = (im_order == Q_order)
        # GAP group from stored gens
        Ggens = [libgap(M) for M in gens]
        Ggap = libgap.Group(Ggens)
        assert int(Ggap.Size()) == aut_order
        Qgens_gap = [libgap.PermList([int(i+1) for i in pr]) for pr in act_perms]
        Qimg = libgap.Group(Qgens_gap)
        hom = libgap.GroupHomomorphismByImages(Ggap, Qimg, Ggens, Qgens_gap)
        assert bool(libgap.IsGroupHomomorphism(hom))
        N = libgap.Kernel(hom)
        res = {
            "p": p, "rep": v, "orbit_size_vectors": osize,
            "B": [[int(x) for x in row] for row in B.rows()],
            "GL": [[int(GL[i][j]) for j in range(8)] for i in range(8)],
            "invariants": [int(x) for x in d],
            "q_multiplicities": {str(q): sum(1 for w,qq in vals if qq==q) for q in sorted(set(qq for w,qq in vals))},
            "theta_even_0_12": theta,
            "root_count": n, "root_rank": int(rk), "root_component_sizes": [int(x) for x in comp_sizes],
            "aut_order": aut_order, "Q_order": Q_order, "Q_id": Qid, "Q_structure": Qsid,
            "image_order": im_order, "surjective": bool(surj),
            "N_order": aut_order // im_order,
            "aut_ngens": len(gens),
            "aut_gens": [[[int(M[i][j]) for j in range(8)] for i in range(8)] for M in gens],
            "act_perms": [list(pr) for pr in act_perms],
        }
        if surj:
            iso = libgap.IsomorphismPermGroup(Ggap)
            Gp = libgap.Image(iso); Np = libgap.Image(iso, N)
            comps = libgap.ComplementClassesRepresentatives(Gp, Np)
            ncomp = int(libgap.Length(comps))
            total = 0
            for H in comps:
                total += aut_order // int(libgap.Normalizer(Gp, H).Size())
            res["splits"] = (ncomp > 0)
            res["complement_classes"] = ncomp
            res["total_sections"] = int(total)
        else:
            res["splits"] = None
        res["seconds"] = float(round(float(time.time()-t1), 2))
        out.append(res)
        print("p", p, "rep", v, "theta", theta, "roots", n, "rk", rk,
              "A", d, "Q", Q_order, Qsid, "|O|", aut_order, "im", im_order,
              "surj", surj, "splits", res["splits"], "comps", res.get("complement_classes"),
              "time", res["seconds"], flush=True)
        json.dump(out, open("idx23.json", "w"), indent=1)
print("done")
