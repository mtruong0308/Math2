#!/usr/bin/env sage
"""Test faster splitting via permutation group conversion for one class."""
import json, time, sys
from sage.libs.gap.libgap import libgap

cl = json.load(open("autos.json"))
sel = (sys.argv[1] if len(sys.argv)>1 else "V4")
target_rep = json.loads(sys.argv[2]) if len(sys.argv)>2 else [1,6,7]
rec = None
for r in cl:
    if r["type"]==sel and r["rep"]==target_rep:
        rec = r; break
assert rec is not None
print("class", rec["type"], rec["rep"], flush=True)
GL = matrix(ZZ, rec["GL"]); L = IntegralLattice(GL); A = L.automorphisms(); G = A.gap()
Ggens = list(G.GeneratorsOfGroup())
act_perms = rec["act_perms"]
Qgens_gap = [libgap.PermList([int(i+1) for i in p]) for p in act_perms]
Q = libgap.Group(Qgens_gap)
print("orders G,Q", int(G.Size()), int(Q.Size()), flush=True)
hom = libgap.GroupHomomorphismByImages(G, Q, Ggens, Qgens_gap)
print("hom ok", bool(libgap.IsGroupHomomorphism(hom)), flush=True)
N = libgap.Kernel(hom)
print("N order", int(N.Size()), flush=True)
t=time.time()
iso = libgap.IsomorphismPermGroup(G)
print("iso", iso, "time", float(time.time()-t), flush=True)
Gp = libgap.Image(iso)
print("Gp order", int(Gp.Size()), "degree", int(libgap.LargestMovedPoint(Gp)) if not libgap.IsTrivial(Gp) else 0, flush=True)
Np = libgap.Image(iso, N)
print("Np order", int(Np.Size()), flush=True)
t=time.time()
comps = libgap.ComplementClassesRepresentatives(Gp, Np)
print("complements", int(libgap.Length(comps)), "time", float(time.time()-t), flush=True)
