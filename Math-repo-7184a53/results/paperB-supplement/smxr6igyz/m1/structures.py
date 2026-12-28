#!/usr/bin/env sage
"""Compute Q and image group IDs/structures and element orders for all 11 classes."""
import json, itertools
from sage.libs.gap.libgap import libgap

cl = json.load(open("autos.json"))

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

def describe(perms, n):
    if not perms:
        return {"order":1,"id":None,"structure":"trivial","element_orders":{}}
    g = libgap.Group([libgap.PermList([int(i+1) for i in p]) for p in perms])
    order = int(g.Size())
    idg = None
    try:
        idg = str(libgap.IdGroup(g))
    except Exception:
        pass
    sd = None
    try:
        sd = str(libgap.StructureDescription(g))
    except Exception:
        pass
    eo = {}
    try:
        for e in g.Elements():
            o = int(libgap.Order(e))
            eo[o] = eo.get(o,0)+1
    except Exception:
        pass
    return {"order":order,"id":idg,"structure":sd,"element_orders":eo}

out=[]
for rec in cl:
    # reconstruct Q auts from q_values
    qvals = [(tuple(w), QQ(q)) for w,q in rec["q_values"]]
    d = rec["invariants"]
    elems = [w for w,q in qvals]
    qmap = {w:q for w,q in qvals}
    idxmap = {w:i for i,w in enumerate(elems)}
    k = len(d)
    Q_perms=[]
    for imgs in itertools.product(elems, repeat=k):
        ok=True
        for j in range(k):
            s=tuple((d[j]*imgs[j][i])%d[i] for i in range(k))
            if any(s): ok=False; break
        if not ok: continue
        perm=[]; seen=set()
        for w in elems:
            img=tuple(sum(w[j]*imgs[j][i] for j in range(k))%d[i] for i in range(k))
            if qmap[img]!=qmap[w] or img in seen: ok=False; break
            seen.add(img); perm.append(idxmap[img])
        if ok and len(seen)==len(elems):
            Q_perms.append(tuple(perm))
    Qdesc = describe(Q_perms, len(elems))
    im_perms = [tuple(p) for p in rec["act_perms"]]
    image_elems = perm_closure(im_perms, len(elems))
    # get closure generators (perms) - use original im_perms as gens
    Idesc = describe(im_perms, len(elems))
    res = {
        "type":rec["type"], "rep":rec["rep"],
        "Q": Qdesc, "image": Idesc, "image_order":len(image_elems),
        "surjective": rec["surjective"],
        "N_order": rec["N_order"], "aut_order": rec["aut_order"],
    }
    out.append(res)
    print(rec["type"], rec["rep"], "Q:", Qdesc, "image:", Idesc, "surj", rec["surjective"], flush=True)
json.dump(out, open("structures.json","w"), indent=1)
