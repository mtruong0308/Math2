import time, sys, json
from fractions import Fraction
from collections import Counter
from sage.all import *
import lib17 as L

TARGET_QDIST = Counter({Fraction(0):3, Fraction(1,4):1, Fraction(1,2):1, Fraction(3,4):3})

def is_target(Q):
    return Q.N == 8 and Q.invariants == (2,2,2) and Q.qdist == TARGET_QDIST

def norm2_classes(G, Q):
    n = G.nrows(); det = int(G.det())
    Ginv = G.inverse()
    H = matrix(ZZ, [[int((det*Ginv)[i,j]) for j in range(n)] for i in range(n)])
    IL = IntegralLattice(H)
    sv = IL.short_vectors(2*det+1)
    S = set()
    for norm, vecs in enumerate(sv):
        if norm != 2*det: continue
        for c in vecs:
            cv = vector(ZZ, c)
            y = Ginv * cv
            key = tuple(L.to_frac(y[i]) % 1 for i in range(n))
            idx = Q.key_to_idx.get(key)
            if idx is not None and idx != 0:
                S.add(idx)
    return S

def process(args):
    comps = tuple(args)
    G = block_diagonal_matrix([L.cartan(c) for c in comps])
    Q = L.QuadModule(G)
    det = int(G.det())
    mm = int(round((det//8)**0.5))
    m = mm
    outo = L.out_order_formula(comps); wR = L.weyl_order(comps); oR = wR*outo
    if m==1:
        NH = 1 if is_target(Q) else 0
        return dict(comps=list(comps), m=m, det=det, outo=outo, wR=wR, oR=oR, isoH=(1 if NH else 0), deltaH=NH, fullH=NH, S=0)
    subs = Q.isotropic_subgroups(m)
    S = norm2_classes(G,Q)
    deltaH=[]; fullH=[]
    for H in subs:
        addQ,qQ,reps,cosets,coset_of,Hperp = Q.quotient(H)
        ok = (len(qQ)==8 and Counter(qQ)==TARGET_QDIST and all(addQ[i][i]==0 for i in range(8)))
        if not ok: continue
        deltaH.append(H)
        if len(H & S)==0:
            fullH.append(H)
    return dict(comps=list(comps), m=m, det=det, outo=outo, wR=wR, oR=oR,
                isoH=len(subs), deltaH=len(deltaH), fullH=len(fullH), S=len(S))

def main():
    from multiprocessing import Pool
    t0=time.time()
    total_mass = QQ(90400907392342867835907019)/QQ(57279969094524451682254848000000)
    types = L.enumerate_ADE_types(23, 128)
    print("num types det<=128:", len(types), flush=True)
    with Pool(4) as pool:
        recs = pool.map(process, [t[0] for t in types], chunksize=1)
    grand = QQ(0)
    out=[]
    for r in recs:
        contrib = QQ(r['fullH'])/QQ(r['oR'])
        grand += contrib
        r['contrib']=str(contrib)
        out.append(r)
        print(f"m={r['m']:2d} R={'+'.join(r['comps']):35s} isoH={r['isoH']:4d} deltaH={r['deltaH']:4d} fullH={r['fullH']:3d} |S|={r['S']:3d} |O(R)|={r['oR']}", flush=True)
    print("grand mass full-root m<=4:", grand, float(grand))
    print("genus mass:", total_mass, float(total_mass))
    print("fraction:", float(grand/total_mass))
    print("time", time.time()-t0)
    json.dump(out, open('mass_m1234.json','w'), indent=1)

if __name__=='__main__':
    main()
