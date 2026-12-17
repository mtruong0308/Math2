import sys, itertools, pickle
sys.path.insert(0,'scripts')
from fractions import Fraction
from collections import defaultdict, Counter
from metric import MG, canonicalize, isometry_search
from cyc import gauss_sum_c

# blocks with total log2 order exponent e
def block_options(maxe):
    opts = []
    # C_r(t): order 2^r, rank 1; t odd mod 8, r>=2 ; r=1: t=1,3
    for r in range(1, maxe+1):
        if r == 1:
            for t in (1,3):
                opts.append((('C',r,t), r, 1))
        else:
            for t in (1,3,5,7):
                opts.append((('C',r,t), r, 1))
    for r in range(1, maxe//2+1):
        opts.append((('E',r), 2*r, 2))
        opts.append((('F',r), 2*r, 4))
    return opts

def gen_multisets(e, opts):
    """multisets of blocks with total order exponent exactly e"""
    # recursive nondecreasing index
    res = []
    def rec(start, remaining, cur):
        if remaining == 0:
            res.append(tuple(cur)); return
        for idx in range(start, len(opts)):
            bl, w, rk = opts[idx]
            if w > remaining: continue
            rec(idx, remaining - w, cur+[bl])
    rec(0, e, [])
    return res

def key_of(g):
    vd = g.value_dist()
    return (g.mods, tuple(sorted(vd.items())))

def reps_2power(e):
    opts = block_options(e)
    ms_list = gen_multisets(e, opts)
    buckets = defaultdict(list)  # key -> list of (g, rep index)
    reps = []
    rep_multisets = []
    for m in ms_list:
        g = canonicalize(MG.from_blocks(list(m)))
        k = key_of(g)
        found = None
        for idx in buckets[k]:
            if isometry_search(g, reps[idx]) is not None:
                found = idx; break
        if found is None:
            idx = len(reps)
            reps.append(g)
            rep_multisets.append([m])
            buckets[k].append(idx)
        else:
            rep_multisets[found].append(m)
    return reps, rep_multisets, len(ms_list)

if __name__ == "__main__":
    for e in range(1,7):
        reps, ms, nms = reps_2power(e)
        # r2 = min sum rank over block multisets
        r2s = []
        for g, mlist in zip(reps, ms):
            r2 = min(sum(1 if b[0]=='C' else (2 if b[0]=='E' else 4) for b in m) for m in mlist)
            r2s.append(r2)
        cvals = [g.gauss_c()[0] for g in reps]
        print("e=%d order=%d multisets=%d classes=%d r2dist=%s" % (e, 2**e, nms, len(reps), dict(sorted(Counter(r2s).items()))), flush=True)
        if e <= 5:
            for g, r2, c in zip(reps, r2s, cvals):
                pass
