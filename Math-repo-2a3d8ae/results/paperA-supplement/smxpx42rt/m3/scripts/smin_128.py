"""s_min for all 150 classes of order 128 via Wall-Durfee block multisets
(value distribution is a complete invariant at order 128 per accepted m4 census;
we additionally verify isometry_search between any colliding keys)."""
import sys, json, time
sys.path.insert(0,'scripts')
from collections import Counter, defaultdict
from metric import MG, canonicalize, isometry_search
from blocks2 import block_options, gen_multisets
from smin_nikulin import U2_from_multiset, has_C1
from smin_extended import smin_with_mlist

e=7
opts=block_options(e)
ms=gen_multisets(e,opts)
print('multisets',len(ms), flush=True)
buckets=defaultdict(list); reps=[]; repms=[]
t0=time.time()
for idx,m in enumerate(ms):
    g=canonicalize(MG.from_blocks(list(m)))
    vd=g.value_dist(); key=(g.mods,tuple(sorted(vd.items())))
    found=None
    # quick key match; verify isometry if collision
    for ridx in buckets[key]:
        if isometry_search(g,reps[ridx]) is not None:
            found=ridx; break
    if found is None:
        idx2=len(reps); reps.append(g); repms.append([m]); buckets[key].append(idx2)
    else:
        repms[found].append(m)
    if (idx+1)%100==0: print('processed',idx+1,'reps',len(reps),'%.1fs'%(time.time()-t0), flush=True)
print('classes',len(reps),'in %.1fs'%(time.time()-t0), flush=True)
rows=[]
for g,ml in zip(reps,repms):
    g=canonicalize(g); s,info=smin_with_mlist(g,ml)
    rows.append({'N':128,'mods':list(g.mods),'a':list(g.a),'c_ab':[[list(k),v] for k,v in g.c.items()],'smin':s,'c':info['c'],'L':info['L'],'r0':info['r0'],'ell':{str(k):v for k,v in info['ell'].items()},'bad':repr(info['bad'])})
print('smin dist',dict(sorted(Counter(r['smin'] for r in rows).items())))
print('bad count',sum(1 for r in rows if r['smin']!=r['r0']))
for r in rows:
    if r['smin']!=r['r0']:
        print('BAD',r['mods'],r['a'],'c',r['c'],'L',r['L'],'s',r['smin'],r['bad'])
json.dump(rows,open('work/smin_128.json','w'),indent=0)
