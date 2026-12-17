import sys, itertools
sys.path.insert(0,'.')
from fractions import Fraction
from math import lcm
from cyc import Cyc, cyc_is_real
from metric import MG
from verify_blocks import formula_tau_block, embed

def block_list(maxexp=9):
    blocks=[]
    for r in range(1,maxexp+1):
        ts=[1,3] if r==1 else [1,3,5,7]
        for t in ts:
            blocks.append((('C',r,t), r))
    for r in range(1,maxexp//2+1):
        blocks.append((('E',r), 2*r))
        blocks.append((('F',r), 2*r))
    # sort by key
    blocks.sort(key=lambda x:(x[1], str(x[0])))
    return blocks

def gen_multisets(blocks, maxexp):
    """yield tuples of blocks (multiset) with total exponent <= maxexp, in canonical order"""
    res=[]
    def rec(idx, cur, remaining):
        # record current (including empty)
        res.append(tuple(cur))
        for i in range(idx, len(blocks)):
            blk,cost = blocks[i]
            if cost > remaining: continue
            cur.append(blk)
            rec(i, cur, remaining-cost)
            cur.pop()
    rec(0, [], maxexp)
    return res

def criterion_real(blocks):
    """eq (blockcrit): for every ell>=0 with no r_i=ell, sum_{r_i>ell} t_i = 0 mod 4."""
    rs=[b[1] for b in blocks if b[0]=='C']
    maxr=max(rs) if rs else 0
    for ell in range(0, maxr+1):
        if ell in rs: continue
        s=sum(b[2] for b in blocks if b[0]=='C' and b[1]>ell) % 4
        if s!=0: return False
    # ell > maxr: sum empty =0 always
    return True

def formula_real(blocks):
    """reality of exact product tau_{2^ell} for all ell=0..maxexp, using block formulas"""
    maxexp=max([b[1] if b[0]=='C' else 2*b[1] for b in blocks], default=0)
    for ell in range(0, maxexp+2):
        # product of formula_tau_block
        prod=Cyc(8, [Fraction(1)])
        for b in blocks:
            f=formula_tau_block(b, ell)
            # multiply in common field lcm(8, ...) all are in Q(zeta_8) (since sqrt2 in Q(zeta8))
            prod=prod*f
        if not cyc_is_real(prod):
            return False
    return True

def vd_real(blocks):
    g=MG.from_blocks(list(blocks))
    vd=g.value_dist()
    return all(vd.get(v,0)==vd.get((-v)%1,0) for v in vd)

if __name__=="__main__":
    blocks=block_list(9)
    ms=gen_multisets(blocks, 9)
    print("number of block multisets total exponent <=9:", len(ms))
    mism=0; nreal=0
    for m in ms:
        cr=criterion_real(m)
        fr=formula_real(m)
        if cr: nreal+=1
        if cr!=fr:
            mism+=1
            if mism<5: print("MISMATCH criterion vs formula:", m, cr, fr)
    print("criterion vs formula mismatches:", mism, "twist-real count:", nreal)
    # direct value distribution check for exponent <=6 (and maybe 7)
    ms6=[m for m in ms if sum((b[1] if b[0]=='C' else 2*b[1]) for b in m) <= 6]
    print("checking direct value distributions for", len(ms6), "multisets (exp<=6)...")
    bad=0
    for m in ms6:
        cr=criterion_real(m)
        vr=vd_real(m)
        if cr!=vr:
            bad+=1
            if bad<10: print("VD MISMATCH", m, cr, vr)
    print("direct vd mismatches (exp<=6):", bad)
