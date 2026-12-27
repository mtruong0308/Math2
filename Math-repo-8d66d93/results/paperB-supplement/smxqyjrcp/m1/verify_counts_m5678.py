"""Independent re-run of the m=5,6,7,8 full-root glue enumeration counts (no orbit/section work)."""
import json, time
from multiprocessing import Pool
from sage.all import *
import lib17 as L
from analyze_lib import is_target_quotient, norm2_classes
from isotropic_general import isotropic_subgroups_general

def work(comps):
    comps=tuple(comps)
    G=block_diagonal_matrix([L.cartan(c) for c in comps])
    det=int(G.det()); m=int(round((det//8)**0.5))
    Q=L.QuadModule(G)
    subs=isotropic_subgroups_general(Q,m)
    S=norm2_classes(G,Q)
    full=0
    for H in subs:
        addQ,qQ,reps,cosets,coset_of,Hperp=Q.quotient(H)
        if is_target_quotient(addQ,qQ) and len(H&S)==0:
            full+=1
    return (comps, m, det, len(subs), full)

def main():
    t0=time.time()
    types=[]
    for m in [5,6,7,8]:
        types += [tuple(t[0]) for t in L.enumerate_ADE_types(23,8*m*m) if t[2]==m]
    assert len(types)==191
    with Pool(4) as pool:
        res=pool.map(work, types, chunksize=1)
    exp={}
    for r in json.load(open('m5678_partial.json')):
        exp[tuple(r['comps'])]=(r['isoH'], r['nfullH'])
    for r in json.load(open('m8_remaining_mass.json')):
        exp[tuple(r['comps'])]=(r['isoH'], r['nfullH'])
    assert len(exp)==191
    bad=[]
    nfull=0; norbits=0
    for comps,m,det,iso,full in res:
        nfull+=full
        if exp[comps]!=(iso,full): bad.append((comps, (iso,full), exp[comps]))
    print("checked types:",len(res))
    print("mismatches vs checkpoint:",bad)
    assert not bad
    print("total isotropic H by m:", {m: sum(r[3] for r in res if r[1]==m) for m in [5,6,7,8]})
    print("total full-root H by m:", {m: sum(r[4] for r in res if r[1]==m) for m in [5,6,7,8]})
    print("total full-root H:", nfull)
    for r in res:
        if r[4]>0:
            print("  fullH>0:", r[1], '+'.join(r[0]), "iso",r[3], "fullH",r[4])
    print("VERIFY COUNTS OK time", round(time.time()-t0,2))

if __name__=='__main__': main()
