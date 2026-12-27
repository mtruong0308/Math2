"""s_min data and combination for direct sums, using Nikulin's conditions."""
import sys
sys.path.insert(0,'scripts')
from math import gcd
from collections import defaultdict
from metric import MG, canonicalize, primary_part
from cyc import gauss_sum_c
from smin_nikulin import U2_from_multiset, has_C1, find_2class, legendre, factor
from enum_small import all_classes
from blocks2 import reps_2power, key_of

# A "data" object is a dict:
#  c: int mod 8
#  ell: dict p -> length l_p
#  oddprod: dict p -> product of (2u) mod p over odd blocks (for p odd)
#  hasC1: bool (2-primary form has a C_1 block)
#  U2: int mod 8 or None
#  blocks2: tuple of blocks (a chosen Wall-Durfee decomposition of 2-part)

def odd_blocks(gp,p):
    blocks=[]
    for i,n in enumerate(gp.mods):
        k=0; m=n
        while m%p==0: m//=p; k+=1
        assert m==1
        ai=gp.a[i]
        assert ai % n == 0, (gp.mods,gp.a,i)
        u=(ai//n) % p
        blocks.append((k,u))
    for (i,j),cij in gp.c.items():
        g=gcd(gp.mods[i],gp.mods[j])
        if cij % g != 0:
            raise ValueError(("cross term",gp.mods,gp.a,gp.c))
    return blocks

def data_of(g):
    g=canonicalize(g)
    c=g.gauss_c()[0]
    N=g.size()
    ps=factor(N)
    ell={}; oddprod={}
    for p in ps:
        gp=primary_part(g,p) if p in ps else MG((),())
        if p==2: continue
        blocks=odd_blocks(gp,p)
        ell[p]=len(blocks)
        prod=1
        for k,u in blocks:
            prod=(prod*(2%p)*u)%p
        oddprod[p]=prod
    # 2-part
    if 2 in ps:
        g2=primary_part(g,2)
        rep,mlist=find_2class(g2)
        # choose first block multiset; U2 invariant verified
        ms=mlist[0]
        ell2=sum(1 if b[0]=='C' else 2 for b in ms)
        c1=any(b[0]=='C' and b[1]==1 for b in ms)
        U=U2_from_multiset(ms) if not c1 else None
        ell[2]=ell2
    else:
        ms=tuple(); c1=False; U=1; ell[2]=0 if False else 0
        # for trivial 2-part, length 0
        ms=tuple(); c1=False; U=1
    d={'c':c,'ell':ell,'oddprod':oddprod,'hasC1':c1,'U2':U,
       'blocks2':tuple(ms),'Nodd':N//(2**sum(1 for _ in []))}
    # store odd part order
    N2=N
    # compute odd part
    e=0; tmp=N
    while tmp%2==0: tmp//=2; e+=1
    d['Aodd']=tmp
    d['N2']=2**e
    return d

def combine(d1,d2):
    c=(d1['c']+d2['c'])%8
    ell={}
    for p in set(d1['ell'])|set(d2['ell']):
        v=d1['ell'].get(p,0)+d2['ell'].get(p,0)
        if v: ell[p]=v
    oddprod={}
    for p in set(d1['oddprod'])|set(d2['oddprod']):
        v1=d1['oddprod'].get(p,1); v2=d2['oddprod'].get(p,1)
        oddprod[p]=(v1*v2)%p
    hasC1=d1['hasC1'] or d2['hasC1']
    if hasC1:
        U=None
    else:
        U=(d1['U2']*d2['U2'])%8
    return {'c':c,'ell':ell,'oddprod':oddprod,'hasC1':hasC1,'U2':U,
            'blocks2':d1['blocks2']+d2['blocks2'],'Aodd':d1['Aodd']*d2['Aodd'],
            'N2':d1['N2']*d2['N2']}

def smin_data(d):
    c=d['c']
    if not d['ell'] or all(v==0 for v in d['ell'].values()):
        # trivial group (all ell zero)
        if all(v==0 for v in d['ell'].values()) and d['Aodd']==1 and d['N2']==1:
            return 0
    r=c
    while True:
        ok=True
        for p,ell in d['ell'].items():
            if r < ell: ok=False; break
        if ok:
            # 2-adic condition
            ell2=d['ell'].get(2,0)
            if 2 in d['ell'] and r==ell2 and not d['hasC1']:
                U=d['U2']; A=d['Aodd']%8
                if not (A==U%8 or A==(-U)%8):
                    ok=False
            # odd p conditions
            if ok:
                for p,ell in d['ell'].items():
                    if p==2: continue
                    if r==ell:
                        # need (A/p) == (oddprod/p) ? 
                        # A = p-part * A_{p'}, condition A_unit == oddprod mod squares
                        Ntot = d['N2'] * d['Aodd']
                        # remove p-part from Ntot
                        Np = Ntot
                        while Np % p == 0: Np//=p
                        lhs = legendre(Np % p, p)
                        rhs = legendre(d['oddprod'][p] % p, p)
                        if lhs != rhs:
                            ok=False; break
        if ok:
            return r
        r += 8

if __name__=="__main__":
    # compare data-based smin with direct smin on N<=32
    from smin_nikulin import smin
    bad=0
    for N in range(1,33):
        for g in all_classes(N):
            g=canonicalize(g)
            d=data_of(g)
            s1=smin(g); s2=smin_data(d)
            if s1!=s2:
                bad+=1; print("MISMATCH",N,g.mods,g.a,s1,s2,d); break
    print("mismatches N<=32:",bad)
