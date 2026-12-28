#!/usr/bin/env sage
"""For each surjective class, extract an explicit complement (section) as
8x8 integer matrices in the L-basis, verify it, and compute the total number
of complements from the GAP conjugacy classes of complements.
Output: sections.json, sections.out
"""
import json, time
from sage.libs.gap.libgap import libgap

cl = json.load(open("autos.json"))

def gap_mat_to_sage(g):
    return matrix(ZZ, [[int(g[i][j]) for j in range(8)] for i in range(8)])

def to_gap_perm(p):
    return libgap.PermList([int(i+1) for i in p])

def perm_closure(gens, n):
    ident = tuple(range(n))
    elems = {ident}
    frontier = [ident]
    while frontier:
        new = []
        for x in frontier:
            for g in gens:
                y = tuple(g[x[i]] for i in range(n))
                if y not in elems:
                    elems.add(y); new.append(y)
        frontier = new
    return elems

out = []
for rec in cl:
    if not rec["surjective"]:
        continue
    t = time.time()
    GL = matrix(ZZ, rec["GL"]); L = IntegralLattice(GL)
    stored = [matrix(ZZ, g) for g in rec["aut_gens"]]
    G = libgap.Group([libgap(M) for M in stored])
    Ggens = [libgap(M) for M in stored]
    act_perms = [tuple(p) for p in rec["act_perms"]]
    assert len(Ggens) == len(act_perms)
    assert int(G.Size()) == rec["aut_order"]
    Qgens_gap = [to_gap_perm(p) for p in act_perms]
    Q = libgap.Group(Qgens_gap)
    hom = libgap.GroupHomomorphismByImages(G, Q, Ggens, Qgens_gap)
    N = libgap.Kernel(hom)
    iso = libgap.IsomorphismPermGroup(G)
    Gp = libgap.Image(iso)
    Np = libgap.Image(iso, N)
    comps = libgap.ComplementClassesRepresentatives(Gp, Np)
    ncomp = int(libgap.Length(comps))
    # total number of complements = sum |Gp|/|N_{Gp}(H)|
    total = 0
    for H in comps:
        norm = libgap.Normalizer(Gp, H)
        total += int(Gp.Size()) // int(norm.Size())
    # extract first complement and map generators back to integral matrices
    H0 = comps[0]
    hgens = list(H0.GeneratorsOfGroup())
    mats = []
    for h in hgens:
        pre = libgap.PreImagesRepresentative(iso, h)
        mats.append(gap_mat_to_sage(pre))
    # verify each matrix is an isometry of L in the L-basis
    for M in mats:
        assert M * GL * M.transpose() == GL
    # verify the matrices generate a group whose image in Q has order |Q|
    # (we check via GAP group generated in G: order should equal |Q|)
    Gmats = [libgap(M) for M in mats]
    K = libgap.Group(Gmats)
    Korder = int(K.Size())
    # image of K under hom
    Kim = libgap.Image(hom, K)
    Kimorder = int(Kim.Size())
    assert Korder == rec["Q_order"], (Korder, rec["Q_order"])
    assert Kimorder == rec["Q_order"]
    res = dict(rec)
    res.update({
        "complement_classes": ncomp,
        "total_complements": int(total),
        "section_generators_Lbasis": [[[int(x) for x in row] for row in M.rows()] for M in mats],
        "section_group_order": Korder,
        "section_image_order": Kimorder,
        "seconds": float(round(float(time.time()-t), 2)),
    })
    out.append(res)
    print(rec["type"], rec["rep"], "Q", rec["Q_order"],
          "complement_classes", ncomp, "total_sections", total,
          "Korder", Korder, "ngen", len(mats), "time", res["seconds"], flush=True)
    json.dump(out, open("sections.json","w"), indent=1)
print("done")
