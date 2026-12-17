from sage.all import *
from collections import Counter
import time
exec(open('search_lib.sage').read())
comps=['A1','A1','A1','A1','A1','D5','D5']
G=gram_of(comps); n=G.nrows(); R=IntegralLattice(G)
det=int(G.det()); m=int(round((det//8)**0.5))
print('comps',comps,'det',det,'m',m,flush=True)
t=time.time(); outs,trunc=out_group(comps,G,limit=20000); print('Out',len(outs),'trunc',trunc,'time',time.time()-t,flush=True)
D,keys=disc_keys(R); print('#keys',len(keys),'time',time.time()-t,flush=True)
iso=[k for k in keys if qval_key(k,G)==0]
print('#iso',len(iso),flush=True)
t=time.time(); subs=all_isotropic_subgroups(keys,G,m,add_key); print('#subs order',m,len(subs),'time',time.time()-t,flush=True)
rc=roots_count_R(comps)
stats=Counter(); fulls=[]
for H in subs:
    res=analyze_H(comps,H,G,R,keys,None,outs,rc)
    if res is None: stats['notdelta']+=1; continue
    stats['delta']+=1
    if res['fullroot']:
        stats['full']+=1
        fulls.append((res['stab_size'],res['action_trivial'],res['invol_nontriv'],len(H)))
    else:
        stats['nonfull']+=1
print('stats',dict(stats),flush=True)
print('full outcomes',fulls[:50],flush=True)
