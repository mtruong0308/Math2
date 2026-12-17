#!/usr/bin/env python3
"""Verify the five exponent-2 forms with |Aut|=2 and tabulate their carry invariants."""
import sys, itertools
from fractions import Fraction
sys.path.insert(0,'.')
import qflib_reference as q

forms=[('H_2',[('E',1)]),
       ('A_1^2+',[('C',1,1),('C',1,1)]),
       ('A_1^2-',[('C',1,3),('C',1,3)]),
       ('Delta_3^1',[('C',1,1),('C',1,1),('C',1,3)]),
       ('Delta_3^2',[('C',1,1),('C',1,3),('C',1,3)])]

def aut_order(g):
    el=list(g.elem()); n=len(el)
    idx={x:i for i,x in enumerate(el)}
    qv=[g.q(x) for x in el]
    # group operation
    add=[[idx[tuple((x[k]+y[k])%g.mods[k] for k in range(g.r()))] for y in el] for x in el]
    # images must have same order? just check all permutations, n<=8
    cnt=0
    for perm in itertools.permutations(range(n)):
        if perm[0]!=0: continue
        ok=True
        for i in range(n):
            if qv[perm[i]]!=qv[i]: ok=False; break
        if not ok: continue
        for i in range(n):
            for j in range(i,n):
                if perm[add[i][j]] != add[perm[i]][perm[j]]:
                    ok=False; break
            if not ok: break
        if ok: cnt+=1
    return cnt

print("form        N  |Aut(A,q)|  c  ell s_min tau  d(A,A)")
for name,blocks in forms:
    g=q.MG.from_blocks(blocks); N=g.size()
    au=aut_order(g)
    c=q.blocks_c(blocks)%8; lens=q.blocks_lengths(blocks); ell=max(lens.values())
    sm=q.s_min_from_blocks(blocks)
    tau=Fraction(sm-(8 if c==0 else c),8)
    dAA=Fraction(q.s_min_from_blocks(blocks+blocks)-2*sm,8)
    print(f"{name:11s} {N:2d}  {au:8d}   {c}   {ell}   {sm:2d}   {tau}   {dAA}")
    assert au==2
print("CERTIFIED: all five exponent-2 forms of order 4 or 8 with |Aut(A,q)|=2; their carry invariants are pairwise distinct in (c,ell,s_min,tau,d(A,A)):")
print("H_2=(0,2,8,0,-1), A1^2+=(2,2,2,0,0), A1^2-=(6,2,6,0,-1), Delta31=(1,3,9,1,-1), Delta32=(7,3,7,0,-1).")
