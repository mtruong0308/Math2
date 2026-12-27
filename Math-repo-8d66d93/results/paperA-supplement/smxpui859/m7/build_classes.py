import sys,time,pickle,os
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0,os.path.join(HERE,'..','..','..','.ultramath','smxplacod','m4'))
from collections import defaultdict
from metric import MG,isometry_search,canonicalize
from verify_criterion import block_list,gen_multisets

def exp_of(bl): return bl[1] if bl[0]=='C' else 2*bl[1]

def build(maxe=7):
    blocks=block_list(maxe)
    ms=gen_multisets(blocks,maxe)
    by_key=defaultdict(list)
    for m in ms:
        g=canonicalize(MG.from_blocks(list(m)))
        key=(g.mods, tuple(sorted(g.value_dist().items())))
        by_key[key].append((m,g))
    reps_by_exp=defaultdict(list)
    for (mods,vd),lst in by_key.items():
        reps=[]
        for m,g in lst:
            if not any(isometry_search(g,g2) is not None for m2,g2 in reps):
                reps.append((m,g))
        e=0
        for n in mods:
            t=n
            while t%2==0: t//=2; e+=1
        reps_by_exp[e]+= reps
    return dict(reps_by_exp)

if __name__=='__main__':
    t0=time.time()
    reps=build(7)
    pickle.dump(reps,open(os.path.join(HERE,'classes2.pkl'),'wb'))
    print("built", {e:len(v) for e,v in reps.items()}, "time",time.time()-t0)
