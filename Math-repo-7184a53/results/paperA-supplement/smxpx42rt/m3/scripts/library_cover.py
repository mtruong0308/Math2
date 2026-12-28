"""Generate a library of positive definite even lattices (disc forms with a
rank) from rank<=4 exhaustive enumeration + standard ADE lattices, closed
under orthogonal sums and even overlattices, and compare with s_min."""
import sys, time, json, pickle
sys.path.insert(0,'scripts')
from collections import defaultdict, deque
from metric import MG, canonicalize, isometry_search
from enum_small import all_classes
from lattice_enum import even_forms, det_int
from discform import disc_form
from mgops import isotropic_subgroups, quotient_mg
from primary import to_primary
from smin_data import data_of, smin_data

def key(g):
    return (g.mods, tuple(sorted(g.value_dist().items())))

# census |A|<=32
classes={}
allkey={}
for N in range(1,33):
    d={}
    for g in all_classes(N):
        g=canonicalize(to_primary(g))
        d[key(g)]=g
        allkey[key(g)]=(N,g)
    classes[N]=d

def identify(g):
    g=canonicalize(to_primary(g))
    N=g.size()
    d=classes.get(N,{})
    k=key(g)
    if k in d and isometry_search(g,d[k]) is not None:
        return d[k]
    for h in d.values():
        if h.mods==g.mods and isometry_search(g,h) is not None:
            return h
    return None

def ckey(g):
    h=identify(g)
    return None if h is None else key(h)

# standard lattices
def A_lat(n):
    return [[2 if i==j else (-1 if abs(i-j)==1 else 0) for j in range(n)] for i in range(n)]
def D_lat(n):
    # basis e_i-e_{i+1}, e_{n-1}+e_n
    G=[[2]*1 for _ in range(0)]
    # use standard: simple roots alpha_i=e_i-e_{i+1} (i=1..n-1), alpha_n=e_{n-1}+e_n
    # compute Gram via ambient vectors
    vecs=[]
    for i in range(n-1):
        v=[0]*n; v[i]=1; v[i+1]=-1; vecs.append(v)
    v=[0]*n; v[n-2]=1; v[n-1]=1; vecs.append(v)
    return [[sum(vecs[i][k]*vecs[j][k] for k in range(n)) for j in range(n)] for i in range(n)]
def E(n):
    # use standard E8 from m4 / E6 E7 sub-root bases via Cartan matrices
    if n==8:
        return [[2 if i==j else (-1 if (i,j) in [(0,3),(3,0),(1,3),(3,1),(2,3),(3,2),(3,4),(4,3),(4,5),(5,4),(5,6),(6,5),(6,7),(7,6),(4,2),(2,4)] else 0) for j in range(8)] for i in range(8)]
    if n==7:
        # E7: nodes 0..6 with E8 minus node 7? use E8 Cartan induced removing node 7 (0-index) with E8 diagram: 0-3-1? use explicit Cartan from standard
        # Standard E8 Cartan from m4 E8 matrix above (our hardcoded E8 might be wrong ordering); instead build E6,E7 from E8 via explicit simple roots in R^8
        pass
    # use explicit simple roots in R^8 for E8, E7, E6
    roots = {
      8: [(1,-1,0,0,0,0,0,0),(0,1,-1,0,0,0,0,0),(0,0,1,-1,0,0,0,0),(0,0,0,1,-1,0,0,0),
          (0,0,0,0,1,-1,0,0),(0,0,0,0,0,1,-1,0),(0,0,0,0,0,0,1,-1),(0,0,0,0,0,0,1,1)],
    }
    # simpler: use Cartan matrices from known diagrams
    if n==8:
        # E8 Cartan: chain 0-1-2-3-4-5-6 with 7 attached to 2? Use standard Bourbaki: 
        # nodes 1..8: 1-3-4-5-6-7-8 chain, 2 attached to 3? Let's instead use Gram from root system in R^8 and compute Gram matrix.
        pass

def gram_from_roots(vecs):
    n=len(vecs)
    return [[sum(vecs[i][k]*vecs[j][k] for k in range(len(vecs[0]))) for j in range(n)] for i in range(n)]

def E_std(n):
    # simple roots of E_n in R^8 (n=6,7,8), from standard E8 simple roots
    allroots=[
      [2,0,0,0,0,0,0,0],
    ]
    # Bourbaki E8 simple roots in R^8:
    # alpha1 = 1/2(e1+e8 - e2-e3-e4-e5-e6-e7)
    # alpha2 = e1+e2; alpha3 = e2-e1; alpha4=e3-e2; ... alpha8=e7-e6
    # use scaled by 2 to get integer? Gram entries integers directly:
    # represent in R^8 with halves; use Fraction
    from fractions import Fraction
    a1=[Fraction(1,2),Fraction(-1,2),Fraction(-1,2),Fraction(-1,2),Fraction(-1,2),Fraction(-1,2),Fraction(-1,2),Fraction(1,2)]
    a2=[1,1,0,0,0,0,0,0]
    a3=[-1,1,0,0,0,0,0,0]
    a4=[0,-1,1,0,0,0,0,0]
    a5=[0,0,-1,1,0,0,0,0]
    a6=[0,0,0,-1,1,0,0,0]
    a7=[0,0,0,0,-1,1,0,0]
    a8=[0,0,0,0,0,-1,1,0]
    roots=[a1,a2,a3,a4,a5,a6,a7,a8]
    # E8 diagram: a1 connected to a2? Let's just take first n and compute Gram; E6=E8 minus last two? Standard: E6 subset {a1..a5,a8}? Hmm.
    # We'll rely on known Gram matrices computed via roots: verify det = 9-n? E6 det3, E7 det2, E8 det1.
    # For E6/E7 choose subsets of the 8 roots whose Gram det is 3/2.
    import itertools
    target={6:3,7:2,8:1}[n]
    for comb in itertools.combinations(range(8), n):
        vs=[roots[i] for i in comb]
        G=[[sum(vs[i][k]*vs[j][k] for k in range(8)) for j in range(n)] for i in range(n)]
        if det_int([[int(x) for x in row] for row in G])==target:
            # check even diagonal
            if all(int(G[i][i])%2==0 for i in range(n)):
                return [[int(x) for x in row] for row in G]
    raise RuntimeError("no E")

if __name__=="__main__":
    t0=time.time()
    minrank={}  # class key -> min rank
    def add(g, r):
        k=ckey(g)
        if k is None:
            return False
        if k not in minrank or r < minrank[k]:
            minrank[k]=r; return True
        return False

    # rank 1..4 exhaustive
    for r in range(0,5):
        for D in range(1,33):
            if r==0:
                forms=[[]] if D==1 else []
            else:
                forms=even_forms(r,D)
            for G in forms:
                if G==[]:
                    add(MG((),()),0); continue
                add(disc_form(G), r)
    print("after low rank",len(minrank),"time %.1f"%(time.time()-t0), flush=True)
    # standard ADE rank 5..12
    std=[]
    for n in range(5,12):
        std.append((n,A_lat(n)))  # A_n rank n det n+1
    for n in range(5,13):
        std.append((n,D_lat(n)))  # D_n rank n det 4
    for n in (6,7,8):
        std.append((n,E_std(n)))
    for r,G in std:
        if det_int(G)<=32:
            add(disc_form(G), r)
    print("after ADE",len(minrank),"time %.1f"%(time.time()-t0), flush=True)

    # closure under overlattices and sums
    changed=True
    it=0
    while changed:
        changed=False; it+=1
        items=[(k,minrank[k]) for k in list(minrank)]
        # overlattices
        for k,r in items:
            g=allkey[k][1]
            subs=isotropic_subgroups(g)
            for K in subs:
                if len(K)>1:
                    q=quotient_mg(g,K)
                    if q.size()<=32 and add(q,r): changed=True
        # sums
        items=[(k,minrank[k]) for k in list(minrank)]
        for i in range(len(items)):
            k1,r1=items[i]; g1=allkey[k1][1]
            for j in range(i,len(items)):
                k2,r2=items[j]; g2=allkey[k2][1]
                if r1+r2>12 or g1.size()*g2.size()>32: continue
                g=g1.orthogonal(g2)
                if add(g,r1+r2): changed=True
        print("iter",it,"library size",len(minrank),"time %.1f"%(time.time()-t0), flush=True)
        if it>10: break
    # compare with smin
    mism=[]
    for k,(N,g) in allkey.items():
        s=smin_data(data_of(g))
        if minrank.get(k)!=s:
            mism.append((N,g.mods,g.a,g.c,"smin",s,"library",minrank.get(k)))
    print("classes covered with exact s_min:",sum(1 for k in allkey if minrank.get(k)==smin_data(data_of(allkey[k][1]))),"/",len(allkey))
    print("mismatches:",len(mism))
    for m in mism[:80]: print(m)
    pickle.dump(minrank,open('work/minrank_library.pkl','wb'))
