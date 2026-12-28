import json, time
from multiprocessing import Pool
from sage.all import *
import lib17 as L
from analyze_lib import *
from isotropic_general import isotropic_subgroups_general
def work(comps):
    comps=tuple(comps)
    G=block_diagonal_matrix([L.cartan(c) for c in comps])
    n=G.nrows(); det=int(G.det()); m=int(round((det//8)**0.5))
    Q=L.QuadModule(G)
    subs=isotropic_subgroups_general(Q,m)
    S=norm2_classes(G,Q)
    fullH=[]
    for H in subs:
        addQ,qQ,reps,cosets,coset_of,Hperp=Q.quotient(H)
        if not is_target_quotient(addQ,qQ): continue
        if len(H&S)==0: fullH.append(sorted(int(x) for x in H))
    outo=L.out_order_formula(comps); wR=L.weyl_order(comps); roots=L.roots_count_R(comps)
    return dict(comps=list(comps), m=m, detR=det, isoH=len(subs), S=len(S), nfullH=len(fullH),
                fullH=fullH, Out=outo, W=wR, roots=roots, oR=outo*wR)
if __name__=='__main__':
    rem=[('A3','A3','D4','D6','E7'),('A3','A3','D5','D5','E7'),('A3','A7','D4','D9'),('A3','A7','D5','D8'),('A3','A7','D6','D7'),('A3','D4','D4','D5','E7'),('A7','D4','D4','D8'),('A7','D4','D5','D7'),('A7','D4','D6','D6'),('A7','D5','D5','D6'),('D4','D4','D4','D4','E7')]
    t0=time.time()
    with Pool(4) as pool:
        res=pool.map(work, rem, chunksize=1)
    json.dump(res, open('m8_remaining_mass.json','w'))
    for r in res:
        print(r['comps'], 'iso',r['isoH'],'S',r['S'],'fullH',r['nfullH'],'Out',r['Out'],'oR',r['oR'], flush=True)
    print('time',time.time()-t0)
