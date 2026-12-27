import sys, time, itertools
from collections import defaultdict, Counter
sys.path.insert(0,'../../../.ultramath/smxplacod/m4')
from metric import MG, isometry_search, find_anti_isometry
from verify_criterion import block_list, gen_multisets

def exp_of(bl):
    return bl[1] if bl[0]=='C' else 2*bl[1]

def all_2classes(maxexp=7, verbose=True):
    blocks=block_list(maxexp)
    ms=[m for m in gen_multisets(blocks,maxexp) if sum(exp_of(b) for b in m)<=maxexp]
    if verbose: print("multisets",len(ms))
    by_key=defaultdict(list)
    for m in ms:
        g=MG.from_blocks(list(m))
        if not g.is_nondegenerate(): continue
        key=(g.mods, tuple(sorted(g.value_dist().items())))
        by_key[key].append((m,g))
    reps_by_exp=defaultdict(list)
    collisions=[]
    t0=time.time()
    for key,lst in by_key.items():
        reps=[]
        for m,g in lst:
            found=None
            for m2,g2 in reps:
                if isometry_search(g,g2) is not None:
                    found=(m2,g2); break
            if found is None:
                reps.append((m,g))
            else:
                if m!=found[0]:
                    collisions.append((m, found[0]))
        e=0
        for n in key[0]:
            t=n
            while t%2==0: t//=2; e+=1
        for r in reps:
            reps_by_exp[e].append(r)
    if verbose: print("dedupe time", time.time()-t0, "collisions",len(collisions))
    return reps_by_exp, collisions

if __name__=='__main__':
    reps,coll=all_2classes(7)
    for e in sorted(reps):
        print("order",2**e,"classes",len(reps[e]))
    print("sample collisions", coll[:5])
