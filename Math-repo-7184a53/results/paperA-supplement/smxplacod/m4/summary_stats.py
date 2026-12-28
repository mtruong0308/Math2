import sys, json
sys.path.insert(0,'.')
from collections import Counter, defaultdict
from verify_criterion import block_list, gen_multisets
from metric import MG, canonicalize, find_anti_isometry
from enum_small import all_classes
from cyc import gauss_sum_c

def is_twist_real(g):
    vd=g.value_dist()
    return all(vd.get(v,0)==vd.get((-v)%1,0) for v in vd)

def reps_2power(e):
    blocks=block_list(e)
    ms=[m for m in gen_multisets(blocks,e) if sum((b[1] if b[0]=='C' else 2*b[1]) for b in m)==e]
    keys={}
    for m in ms:
        g=canonicalize(MG.from_blocks(list(m)))
        key=(g.mods, tuple(sorted(g.value_dist().items())))
        keys.setdefault(key,g)
    return list(keys.values()), len(ms)

def stats_for(groups, want_inv=False, want_anti=False):
    cdist=Counter(); nreal=0; ngauss=0; ninv=0; nanti=0; realc=Counter()
    for g in groups:
        c=g.gauss_c()[0]; cdist[c]+=1
        r=is_twist_real(g); gr=(c in (0,4))
        nreal+=r; ngauss+=gr
        if r:
            realc[c]+=1
            if want_anti and find_anti_isometry(g, want_involution=False) is not None: nanti+=1
            if want_inv and find_anti_isometry(g, want_involution=True) is not None: ninv+=1
    return dict(classes=len(groups), real=nreal, gauss=ngauss, inv=ninv, anti=nanti,
                cdist=dict(sorted(cdist.items())), realc=dict(sorted(realc.items())))

if __name__=="__main__":
    out={}
    for N in range(1,33):
        cls=all_classes(N)
        st=stats_for(cls, want_inv=(N in (1,4,9,16,25)), want_anti=(N in (1,4,9,16,25)))
        out[N]=st
    # 2-powers
    for e in [6,7,8]:
        reps,nms=reps_2power(e)
        st=stats_for(reps, want_inv=True, want_anti=True)
        st['block_multisets']=nms
        out[2**e]=st
    # odd
    for N in [49,81,121,125]:
        cls=all_classes(N)
        st=stats_for(cls, want_inv=(N in (49,81,121,125)), want_anti=(N in (49,81,121,125)))
        out[N]=st
    for N in sorted(out):
        print(N, json.dumps(out[N]))
    json.dump(out, open('summary_stats.json','w'))
