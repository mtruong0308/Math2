#!/usr/bin/env python3
"""Exact check of Theorem 5.3 lower bound: no Lagrangian extension failure
among real metric groups of order < 16 (orders 1,4,9), and order 16 examples."""
import sys, itertools, pickle, math, os
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0,os.path.join(HERE,'..','..','..','.ultramath','smxplacod','m4'))
from metric import MG, canonicalize, find_anti_isometry
from enum_small import all_classes
from math import gcd, isqrt

def apply(g,sig,x): return tuple(sum(x[i]*sig[i][k] for i in range(g.r))%g.mods[k] for k in range(g.r))
def all_aut_anti(g):
    elems=list(g.elem()); mods=g.mods; cand=[]
    for i,n in enumerate(mods):
        ranges=[]
        for m in mods:
            step=m//gcd(m,n); ranges.append(range(0,m,step))
        cand.append(list(itertools.product(*ranges)))
    auts=[]; antis=[]
    for imgs in itertools.product(*cand):
        img={apply(g,imgs,x) for x in elems}
        if len(img)!=len(elems): continue
        auts.append(imgs)
        if all(g.q(apply(g,imgs,x))==(-g.q(x))%1 for x in elems): antis.append(imgs)
    return auts,antis
def lagrangians(g):
    n=g.size(); t=isqrt(n)
    if t*t!=n: return []
    zero=tuple(0 for _ in g.mods); elems=list(g.elem())
    iso=[x for x in elems if g.q(x)==0]
    subs=set()
    for a in iso:
        for b in iso:
            H={zero}; stack=[zero]
            while stack:
                u=stack.pop()
                for gen in (a,b):
                    v=tuple((u[i]+gen[i])%g.mods[i] for i in range(g.r))
                    if v not in H: H.add(v); stack.append(v)
            if len(H)==t and all(g.q(x)==0 for x in H): subs.add(frozenset(H))
    return [set(H) for H in subs]
def check_group(g):
    Ls=lagrangians(g)
    if not Ls: return None
    auts,antis=all_aut_anti(g)
    real = len(antis)>0
    res={'real':real,'nAnti':len(antis),'nAut':len(auts),'nLagr':len(Ls),'failures':0}
    for L in Ls:
        Llist=sorted(L); restr=set()
        for sig in antis:
            if all(apply(g,sig,x) in L for x in L): restr.add(tuple(apply(g,sig,x) for x in Llist))
        zero=tuple(0 for _ in g.mods)
        add={(x,y):tuple((x[i]+y[i])%g.mods[i] for i in range(g.r)) for x in Llist for y in Llist}
        perms=[]
        for perm in itertools.permutations(Llist):
            mp=dict(zip(Llist,perm))
            if mp[zero]!=zero: continue
            if all(mp[add[(x,y)]]==tuple((mp[x][i]+mp[y][i])%g.mods[i] for i in range(g.r)) for x in Llist for y in Llist): perms.append(perm)
        if real and len(restr)<len(perms): res['failures']+=1
    return res

reps=pickle.load(open(os.path.join(HERE,'classes2.pkl'),'rb'))
for order,groups in [(1,reps[0]),(4,reps[2]),(9,[(('odd9',),g) for g in all_classes(9)]),(16,reps[4]),(25,[])]:
    if order==25:
        # odd cyclic Z/25, q=x^2/25
        groups=[(('Z25',), canonicalize(MG((25,),(25,),{})))]
    nchecked=0; nreal_lagr=0; nfail=0
    for m,g in groups:
        r=check_group(g)
        if r is None: continue
        nchecked+=1
        if r['real']:
            nreal_lagr+=1
            nfail+=r['failures']
            print(f"order {order}: class {m} mods={g.mods} real skip={r['nAnti']} Aut={r['nAut']} #Lagr={r['nLagr']} failures={r['failures']}")
    print(f"SUMMARY order {order}: real classes with Lagrangian={nreal_lagr}, failures={nfail}")
