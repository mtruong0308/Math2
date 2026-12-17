#!/usr/bin/env sage
"""Decide splitting of 1 -> N -> O(L) -> Q -> 1 for the 11 index-4 sublattices of E8,
using GAP complement computation.  Assumes autos.json (with act_perms) exists.
Output: split.out / split.json
"""
import json, time
from sage.libs.gap.libgap import libgap

cl = json.load(open("autos.json"))

def to_gap_perm(p, n):
    return libgap.PermList([int(i+1) for i in p])

out = []
for rec in cl:
    t = time.time()
    GL = matrix(ZZ, rec["GL"])
    stored = [matrix(ZZ, g) for g in rec["aut_gens"]]
    Ggens = [libgap(M) for M in stored]
    G = libgap.Group(Ggens)
    act_perms = rec["act_perms"]
    assert len(Ggens) == len(act_perms)
    assert int(G.Size()) == rec["aut_order"]
    Qgens_gap = [to_gap_perm(p, 16) for p in act_perms]
    Q = libgap.Group(Qgens_gap)
    Qorder = int(Q.Size())
    orderG = int(G.Size())
    assert orderG == rec["aut_order"]
    surj = (Qorder == rec["image_order"] == rec["Q_order"])
    res = dict(rec)
    res["gap_orderG"] = orderG
    res["gap_Qorder"] = Qorder
    if not surj:
        res["splits"] = None
        res["split_note"] = "not surjective"
        print(rec["type"], rec["rep"], "not surjective (image order", rec["image_order"], "Q", rec["Q_order"], ")", flush=True)
        out.append(res)
        continue
    # homomorphism G -> Q sending stored generators to act_perms
    # build G from stored matrices to ensure generator alignment: use A.gap() and stored same order?
    hom = libgap.GroupHomomorphismByImages(G, Q, Ggens, Qgens_gap)
    ishom = bool(libgap.IsGroupHomomorphism(hom))
    res["is_hom"] = ishom
    if not ishom:
        print("ERROR hom not valid", rec["type"], rec["rep"], flush=True)
        out.append(res)
        continue
    N = libgap.Kernel(hom)
    Nord = int(N.Size())
    res["gap_Norder"] = Nord
    assert Nord == rec["N_order"], (Nord, rec["N_order"])
    # compute complements in a permutation representation (much faster)
    try:
        iso = libgap.IsomorphismPermGroup(G)
        Gp = libgap.Image(iso)
        Np = libgap.Image(iso, N)
        comps = libgap.ComplementClassesRepresentatives(Gp, Np)
        ncomp = int(libgap.Length(comps))
        res["complement_classes"] = ncomp
        res["splits"] = (ncomp > 0)
        orders = []
        for H in comps:
            orders.append(int(H.Size()))
        res["complement_orders"] = orders
        res["perm_degree"] = int(libgap.LargestMovedPoint(Gp)) if not libgap.IsTrivial(Gp) else 0
    except Exception as e:
        res["splits"] = None
        res["error"] = str(e)
    res["split_seconds"] = float(round(float(time.time()-t), 2))
    print(rec["type"], rec["rep"], "|G|", orderG, "Q", Qorder, "N", Nord,
          "splits=", res.get("splits"), "comps=", res.get("complement_classes"),
          "time", res["split_seconds"], flush=True)
    out.append(res)
    with open("split.json", "w") as f:
        json.dump(out, f, indent=1)
print("done")
