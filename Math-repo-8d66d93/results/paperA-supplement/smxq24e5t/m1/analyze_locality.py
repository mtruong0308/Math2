"""Analyse local invariants and coarse counterexamples on the 523 census.

Defines the local-boundary invariant tuple that enters Nikulin's condition and
verifies that tau is a function of it.  Also searches for non-isometric forms
with the same coarse invariant tuple and records counterexample pairs.
"""
import sys, os, pickle, collections, math, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from qflib import (blocks_c, blocks_lengths, blocks_order, boundary_conditions,
                   s_min_from_blocks, legendre, has_C1, U2_of_blocks, block_c)

rows=pickle.load(open('census.pkl','rb'))

def p_of_block(b):
    b=tuple(b)
    return 2 if b[0] in ('C','E','F') else b[1]

def local_c(blocks,p):
    return sum(block_c(tuple(b)) for b in blocks if p_of_block(b)==p)%8

def vp(n,p):
    e=0
    while n%p==0:
        n//=p; e+=1
    return e

def local_invariant(r):
    blocks=[tuple(b) for b in r['blocks']]
    N=r['N']; c=r['c']; ell=r['ell']; lens=blocks_lengths(blocks)
    # per-prime local data
    primes=sorted(set(lens)|{2,3,5,7,11,13,17,19,23,29,31})
    loc=[]
    for p in sorted(lens):
        cp=local_c(blocks,p)
        if p==2:
            c1=has_C1(blocks)
            U=None if c1 else U2_of_blocks(blocks)
            loc.append((2,vp(N,2),lens[p],cp,c1,U))
        else:
            prod=1
            for b in blocks:
                if p_of_block(b)==p and b[0]=='U':
                    prod=(prod*(2*b[3]))%p
            loc.append((p,vp(N,p),lens[p],cp,prod))
    # boundary datum at p attaining ell
    bd=[]
    for p in sorted(lens):
        if lens[p]!=ell: continue
        if p==2:
            if has_C1(blocks): bd.append((2,'C1',1))
            else:
                Nodd=N
                while Nodd%2==0: Nodd//=2
                bd.append((2,'U2',Nodd%8,U2_of_blocks(blocks),1 if (Nodd%8==U2_of_blocks(blocks)%8 or Nodd%8==(-U2_of_blocks(blocks))%8) else 0))
        else:
            Np=N
            while Np%p==0: Np//=p
            prod=1
            for b in blocks:
                if p_of_block(b)==p and b[0]=='U': prod=(prod*(2*b[3]))%p
            bd.append((p,'odd',Np%p,legendre(Np%p,p),prod%p,legendre(prod,p),1 if legendre(Np%p,p)==legendre(prod,p) else 0))
    return (r['ell']%8, c, tuple(loc), tuple(bd))

# Group by full local invariant tuple including per-prime local group data and c_p
g=collections.defaultdict(list)
for idx,r in enumerate(rows):
    g[local_invariant(r)].append(idx)
bad=0
for key,idxs in g.items():
    taus=set(rows[i]['tau'] for i in idxs)
    if len(taus)>1:
        bad+=1; print('MIXED TAU under local invariants',key,[(rows[i]['N'],rows[i]['blocks'],rows[i]['tau']) for i in idxs])
print('local-invariant cells:',len(g),'mixed tau cells:',bad)
coll=[(k,v) for k,v in g.items() if len(v)>1]
print('cells with >1 non-isometric class:',len(coll))
if coll:
    for k,v in coll[:10]:
        print(' cell size',len(v),'N',[rows[i]['N'] for i in v],
              'blocks',[rows[i]['blocks'] for i in v],
              'taus',[rows[i]['tau'] for i in v])
# Check weaker: local boundary datum alone determines tau
g2=collections.defaultdict(list)
for idx,r in enumerate(rows):
    key=local_invariant(r)
    # key has ell%8, c, full loc; tau formula uses only ell%8,c, bd; extract:
    g2[(key[0],key[1],key[3])].append(idx)
bad2=sum(1 for k,v in g2.items() if len(set(rows[i]['tau'] for i in v))>1)
print('boundary-datum cells:',len(g2),'mixed tau:',bad2)
# Pair counterexamples by same (N, mods, c, ell) but different tau (from census)
group=collections.defaultdict(list)
for idx,r in enumerate(rows):
    group[(r['N'],tuple(r['mods']),r['c'],r['ell'])].append(idx)
mixed=[]
for key,idxs in group.items():
    if len(set(rows[i]['tau'] for i in idxs))>1:
        mixed.append((key,[(rows[i]['blocks'],rows[i]['s_min'],rows[i]['tau']) for i in idxs]))
print('mixed (N,group type,c,ell) cells:',len(mixed))
for m in mixed[:8]: print('  ',m)

# Same order, group type, c, ell AND Witt class example C_3(1) vs C_3(5):
print('C_3(1), C_3(5) census rows:')
for i,r in enumerate(rows):
    if r['N']==8 and r['mods']==[8] and r['c']==1:
        print('   ',r['blocks'],'s_min',r['s_min'],'tau',r['tau'])

# Local-global principle: group by tuple of p-primary local block type? By construction no two global classes
# with same local p-primary isometry class; check by order distribution isn't enough. We record proof instead.
open('locality_analysis.txt','w').write(
  f"local-invariant cells: {len(g)}, mixed tau: {bad}\n"
  f"cells >1 class: {len(coll)}\n"
  f"boundary-datum cells: {len(g2)}, mixed tau: {bad2}\n"
  f"mixed (N,type,c,ell) cells: {len(mixed)}\n")
print('WROTE locality_analysis.txt')
