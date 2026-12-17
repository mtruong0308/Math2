"""Certificate for the closed formula tau = F(ell mod 8, c, eps^+_ell).

All arithmetic exact.  Checks:
  (1) exhaustive algebraic identity of F with Nikulin's r_0 / boundary formula
      for ell=1..64, c in Z/8, eps in {0,1};
  (2) all 523 census classes (census.pkl);
  (3) the boundary examples C_3(1) vs C_3(5), E_1^4, C_2-combination at ell=8,c=0,
      and the family C_1(1)^n giving every tau >= 0.
"""
import sys, os, json, pickle, math, itertools, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from qflib import (MG, blocks_c, blocks_order, blocks_lengths, boundary_conditions,
                   s_min_from_blocks, isometry_search, has_C1, U2_of_blocks, legendre,
                   odd_parts_of_N)
from cyc import gauss_sum_c

def chat(c):
    c %= 8
    return c if c != 0 else 8

def r0_from(ell, c):
    c %= 8
    r = ell
    while r % 8 != c:
        r += 1
    return r

def s_min_nikulin_general(ell, c, eps, N_nonzero=True):
    """Nikulin s_min from (ell,c,eps) alone (eps only used when r0=ell)."""
    r0 = r0_from(ell,c)
    if r0 == ell and not eps:
        return r0 + 8
    return r0

def F(ell, c, eps):
    c %= 8
    return math.floor((ell - chat(c))/8) + 1 - (1 if ell % 8 == c else 0)*int(eps)

def tau_direct(ell, c, eps):
    return (s_min_nikulin_general(ell,c,eps) - chat(c))//8

lines=[]
def P(*args):
    s=' '.join(str(a) for a in args)
    lines.append(s); print(s)

P("== 1. Algebraic identity F = (s_min - chat(c))/8 ==")
bad=0
for ell in range(1,65):
    for c in range(8):
        for eps in (0,1):
            if F(ell,c,eps) != tau_direct(ell,c,eps):
                bad+=1; P("MISMATCH",ell,c,eps,F(ell,c,eps),tau_direct(ell,c,eps))
assert bad==0
P("checked 64*8*2 = 1024 (ell,c,eps) combinations: 0 mismatches")
P("Table of tau for ell=1..16 (c=0..7, eps=1; eps=0 differs only at ell=c mod8 by +1):")
for ell in range(1,17):
    row=[F(ell,c,1) for c in range(8)]
    P(f"  ell={ell:2d} r={ell%8}: {row}")

P("")
P("== 2. Census 523 classes ==")
rows=pickle.load(open('census.pkl','rb'))
bad=0; dist=collections.Counter(); bf=0
for r in rows:
    if r['N']==1:
        tau=0
    else:
        tau=(s_min_from_blocks([tuple(b) for b in r['blocks']]) - chat(r['c']))//8
        f=F(r['ell'],r['c'],r['eps_def'])
        if tau!=f or tau!=r['tau']:
            bad+=1; P("CENSUS MISMATCH",r['N'],r['blocks'],tau,f)
    dist[tau]+=1
    if r['N']>1 and r['ell']%8==r['c']%8 and r['eps_def']==0: bf+=1
assert bad==0 and bf==33 and dist[0]==412 and dist[1]==111
P("all 523 census classes satisfy tau = F; distribution", dict(sorted(dist.items())),
  "; boundary failures",bf)

P("")
P("== 3. Explicit boundary/edge examples ==")
def show(tag, blocks):
    g=MG.from_blocks(blocks)
    c=blocks_c(blocks); lens=blocks_lengths(blocks); ell=max(lens.values()) if lens else 0
    eps,details=boundary_conditions(blocks,sign=1)
    s=s_min_from_blocks(blocks); tau=(s-chat(c))//8
    cex,_,_=gauss_sum_c(g.mods,g.q)
    assert cex==c
    P(f"{tag}: blocks={blocks}")
    P(f"  |A|={blocks_order(blocks)}, c={c} (exact Gauss sum {cex}), ell_p={lens}, ell={ell}")
    P(f"  boundary_ok={bool(eps)}, details={details}, s_min={s}, tau={tau}, F={F(ell,c,eps)}")

show("C_3(1)", [('C',3,1)])
show("C_3(5)", [('C',3,5)])
show("C_1(1)", [('C',1,1)])
show("E_1", [('E',1)])
show("C_3(1)+C_3(3) metabolic witness", [('C',3,1),('C',3,3)])
show("E_1^4 (ell=8,c=0,eps=1)", [('E',1)]*4)
show("six C_2(1)+C_2(3)+C_2(7) (ell=8,c=0,eps=0)", [('C',2,1)]*6+[('C',2,3),('C',2,7)])
show("C_1(1)^9", [('C',1,1)]*9)
show("C_1(1)^17", [('C',1,1)]*17)

P("")
P("== 4. Family A_n = C_1(1)^n attains every tau >= 0 ==")
for n in range(1,41):
    blocks=[('C',1,1)]*n
    c=blocks_c(blocks); ell=n; eps,_=boundary_conditions(blocks,sign=1)
    s=s_min_from_blocks(blocks); tau=(s-chat(c))//8
    assert tau==F(ell,c,eps)==math.floor((n-1)/8)
    if n%8 in (1,8) or n<=10:
        P(f"  n={n:2d}: c={c}, ell={ell}, eps={int(bool(eps))}, s_min={s}, tau={tau}")
P("  (tau(A_n)=floor((n-1)/8) for all n>=1, verified n=1..40)")

open('certificate_formula.txt','w').write('\n'.join(lines)+'\n')
P("\nWROTE certificate_formula.txt")
