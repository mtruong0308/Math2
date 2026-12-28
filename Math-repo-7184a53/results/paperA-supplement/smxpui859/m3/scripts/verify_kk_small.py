"""Check, for all 102 2-primary quadratic modules of order <=32:
 - group type + (sigma_k: k>=1) determines the polar bilinear linking up to isometry
   (Kawauchi-Kojima Theorem 4.1, checked numerically);
 - the refinement q is not determined by (group type, sigma_{k>=1}): E_1 vs F_1 etc.;
 - group type + sigma_0..sigma_r is injective.
"""
import sys, os
from collections import defaultdict, deque
sys.path.insert(0, os.path.dirname(__file__))
import q2lib
from q2lib import *

def bilin_iso(g1,g2):
    assert g1.mods==g2.mods
    r=g1.r
    cand=[]
    for i in range(r):
        ei=tuple(1 if k==i else 0 for k in range(r))
        cand.append([x for x in q2lib._hom_candidates(g1,i) if g2.b(x,x)==g1.b(ei,ei)])
    b1={}
    for i in range(r):
        ei=tuple(1 if k==i else 0 for k in range(r))
        for j in range(r):
            ej=tuple(1 if k==j else 0 for k in range(r)); b1[(i,j)]=g1.b(ei,ej)
    def generates(chosen):
        S={tuple(0 for _ in range(r))}; dq=deque([tuple(0 for _ in range(r))])
        while dq:
            u=dq.popleft()
            for h in chosen:
                v=tuple((u[k]+h[k])%g1.mods[k] for k in range(r))
                if v not in S: S.add(v); dq.append(v)
        return len(S)==g1.size()
    chosen=[]
    def rec(i):
        if i==r: return tuple(chosen) if generates(chosen) else None
        for x in cand[i]:
            ok=True
            for j in range(i):
                if g2.b(x,chosen[j])!=b1[(i,j)]: ok=False; break
            if not ok: continue
            chosen.append(x); ans=rec(i+1)
            if ans is not None: return ans
            chosen.pop()
        return None
    return rec(0)

classes=classes_2primary(5)
rows=[]
for e,mods,g in classes:
    seq=sigma_sequence_MG(g,kmax=e+1)
    rows.append((e,mods,g,seq))
groups=defaultdict(list); groups0=defaultdict(list)
for e,mods,g,seq in rows:
    groups[(mods,tuple(seq[1:]))].append(g)
    groups0[(mods,tuple(seq))].append(g)
pairs=0; bad=0
for key,gs in groups.items():
    if len(gs)>1:
        for i in range(len(gs)):
            for j in range(i+1,len(gs)):
                pairs+=1
                if bilin_iso(gs[i],gs[j]) is None: bad+=1
print(f"classes |A|<=32: {len(rows)}")
print(f"collision groups for (group type, sigma_{{k>=1}}): {sum(1 for v in groups.values() if len(v)>1)}")
print(f"collision pairs checked for polar-bilinear isometry: {pairs}, failures: {bad}")
print(f"collision groups for (group type, sigma_0..sigma_r): {sum(1 for v in groups0.values() if len(v)>1)}")
# explicit E1/F1 witness
E1=MG.from_blocks([('E',1)]); F1=MG.from_blocks([('F',1)])
print("E1 seq:", sigma_sequence_MG(E1,kmax=3), "F1 seq:", sigma_sequence_MG(F1,kmax=3))
assert bad==0 and len(groups0)==len(rows)
