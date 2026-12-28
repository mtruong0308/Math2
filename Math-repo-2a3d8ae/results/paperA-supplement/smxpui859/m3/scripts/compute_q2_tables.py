"""Q2: exact computation of Kawauchi-Kojima / higher Gauss phases sigma_k.

Run: python3 scripts/compute_q2_tables.py
Outputs a deterministic text table and assertions (exit 0 iff all pass).
"""
import sys, os, itertools
from collections import Counter, defaultdict
sys.path.insert(0, os.path.dirname(__file__))
from q2lib import *

lines=[]
def out(s=''):
    print(s); lines.append(s)

out("Q2: exact Kawauchi-Kojima / higher Gauss phases")
out("Definitions: sigma_k(A,q) = phase (in Z/8) of tau_{2^k}(q)=sum_a exp(2pi i 2^k q(a));")
out("sigma_k = infinity if tau_{2^k}(q)=0.  k=0 is c(A,q).")
out()

# 1. block formulas vs direct exact sums
out("== 1. Block formulas checked against exact cyclotomic sums ==")
checks=0
for r in range(1,5):
    for t in [1,3,5,7]:
        blocks=[('C',r,t)]
        g=MG.from_blocks(blocks); vals=g.qvals_list()
        for k in range(0,r+2):
            sig,M=gauss_phase(vals,1<<k)
            form=sigma_blocks0(blocks) if k==0 else sigma_blocks(blocks,k)
            assert sig==form,(blocks,k,sig,form)
            checks+=1
for typ in ['E','F']:
    for r in range(1,5):
        blocks=[(typ,r)]
        g=MG.from_blocks(blocks); vals=g.qvals_list()
        for k in range(0,r+2):
            sig,M=gauss_phase(vals,1<<k)
            form=sigma_blocks0(blocks) if k==0 else sigma_blocks(blocks,k)
            assert sig==form,(blocks,k,sig,form)
            checks+=1
for p in [3,5,7,11,13]:
    for kexp in [1,2,3]:
        if p**kexp>2500: continue
        for u in range(1,min(p,6)):
            blocks=[('U',p,kexp,u)]
            g=MG.from_blocks(blocks)
            if g.size()>400: continue
            vals=g.qvals_list()
            for k in range(0,6):
                sig,M=gauss_phase(vals,1<<k)
                form=sigma_blocks0(blocks) if k==0 else sigma_blocks(blocks,k)
                assert sig==form,(blocks,k,sig,form)
                checks+=1
out(f"All {checks} exact block checks passed (C_r(t) r<=4, E_r,F_r r<=4, O(p,k,u) samples).")
out()

# 2. block table (formula values)
out("== 2. Block sequence tables ==")
out("C_r(t): sigma_k for k=1..r+1; sigma_0=c")
for r in range(1,5):
    for t in [1,3,5,7]:
        blocks=[('C',r,t)]
        seq=[sigma_blocks0(blocks)]+[sigma_blocks(blocks,k) for k in range(1,r+2)]
        out(f"  C_{r}({t}): sigma_0..{r+1} = {seq}")
out()
out("E_r, F_r: sigma_0..r+1")
for typ in ['E','F']:
    for r in range(1,5):
        blocks=[(typ,r)]
        seq=[sigma_blocks0(blocks)]+[sigma_blocks(blocks,k) for k in range(1,r+2)]
        out(f"  {typ}_{r}: {seq}")
out()
out("O(p,k,u) samples: sigma_0..4")
for p,kexp,u in [(3,1,1),(3,1,2),(3,2,1),(5,1,1),(5,1,2),(7,1,1),(7,1,3),(13,1,2),(3,3,1),(5,3,2)]:
    blocks=[('U',p,kexp,u)]
    seq=[sigma_blocks0(blocks)]+[sigma_blocks(blocks,k) for k in range(1,5)]
    out(f"  O({p},{kexp},{u}): {seq}")
out()

# 3. census of 2-primary isometry classes through |A|<=32
out("== 3. 2-primary isometry classes |A|<=32: exact sequences ==")
classes=classes_2primary(5)
by_order=Counter()
seq_by_type=defaultdict(list)
keys0=set(); keys1=Counter()
for e,mods,g in classes:
    seq=sigma_sequence_MG(g,kmax=e+1)
    assert all(x==0 for x in seq[e+1:])
    by_order[g.size()]+=1
    seq_by_type[mods].append(tuple(seq))
    k0=(mods,tuple(seq))
    k1=(mods,tuple(seq[1:]))
    assert k0 not in keys0, ("not unique with sigma0",mods,seq)
    keys0.add(k0)
    keys1[k1]+=1
out("class counts by order: "+", ".join(f"{n}:{c}" for n,c in sorted(by_order.items())))
out(f"total 2-primary classes |A|<=32: {len(classes)}")
out(f"(group type, sigma_0..sigma_r) collisions: 0 (injective on {len(classes)} classes)")
out(f"group type + sigma_k(k>=1) collision groups: {sum(1 for v in keys1.values() if v>1)} (all are quadratic refinements of one bilinear form)")
out()
out("Sequences by group type (order <= 16):")
for mods in sorted(seq_by_type, key=lambda m:(sum(1 for _ in m), tuple(2**x for x in []), m)):
    # size
    sz=1
    for m in mods: sz*=m
    if sz>16: continue
    cnt=Counter(seq_by_type[mods])
    parts=[f"{list(s)} x{c}" for s,c in sorted(cnt.items(), key=lambda kv: str(kv[0]))]
    out(f"  {mods}: "+"; ".join(parts))
out()

# 4. order-12 class
out("== 4. Order-12 class (reality.tex Prop. N) ==")
blocks12=[('C',1,1),('C',1,1),('U',3,1,2)]
g12=MG.from_blocks(blocks12)
seq12=sigma_sequence_MG(g12,kmax=8)
form12=[sigma_blocks0(blocks12)]+[sigma_blocks(blocks12,k) for k in range(1,9)]
assert seq12==form12
out(f"A=Z_2^2 x Z_3, q=(x^2+y^2)/4+2z^2/3; blocks {blocks12}")
out(f"sigma_0..8 = {seq12}")
out("trivial class sigma_0..8 = "+str(sigma_sequence_MG(MG((),()),kmax=8)))
out("Exact squared magnitudes |tau_{2^k}|^2:")
vals12=g12.qvals_list()
for k in range(0,6):
    sig,M=gauss_phase(vals12,1<<k)
    out(f"  k={k}: sigma={sig}, |tau|^2={M}")
out()

print("\nAll assertions passed.")
open(os.path.join(os.path.dirname(__file__),'..','outputs','tables.txt'),'w').write("\n".join(lines)+"\n")
