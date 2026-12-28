"""Exact extension of the census to orders 49,121,125,169,243,256.

All finite metric groups are enumerated by qflib (exact isometry deduplication)
and tau = F(ell mod 8, c, eps^+_ell) is checked.  Exact Gauss sums are computed
for every class in Q(zeta_N).
"""
import sys, os, json, pickle, time, math, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from qflib import (MG, blocks_c, blocks_order, blocks_lengths, boundary_conditions,
                   s_min_from_blocks, all_classes)
from cyc import gauss_sum_c

def chat(c):
    c%=8
    return c if c!=0 else 8
def F(ell,c,eps):
    c%=8
    return math.floor((ell-chat(c))/8)+1-(1 if ell%8==c else 0)*int(eps)

ORDERS=[49,121,125,169,243,256]
rows=[]; t0=time.time()
for N in ORDERS:
    t=time.time()
    cls=all_classes(N)
    for g in cls:
        blocks=g.blocks
        c=blocks_c(blocks)
        lens=blocks_lengths(blocks); ell=max(lens.values()) if lens else 0
        eps,details=boundary_conditions(blocks,sign=1)
        s=s_min_from_blocks(blocks)
        tau=(s-chat(c))//8
        assert tau==F(ell,c,eps)
        cex,_,_=gauss_sum_c(g.mods,g.q)
        assert cex==c
        rows.append({'N':N,'mods':list(g.mods),'a':list(g.a),
                     'c_ab':[[list(k),v] for k,v in g.c.items()],
                     'blocks':[list(b) for b in blocks],
                     'c':c,'ell':ell,'lengths':{str(p):e for p,e in sorted(lens.items())},
                     'eps_def':int(bool(eps)),'s_min':s,'tau':tau})
    print('order',N,len(cls),'classes %.2fs'%(time.time()-t),flush=True)
summary={'total':len(rows),'by_order':{},'tau_dist':{},'tau_by_order':{}}
bc=collections.Counter(r['N'] for r in rows)
td=collections.Counter(r['tau'] for r in rows)
tbn=collections.defaultdict(collections.Counter)
for r in rows: tbn[r['N']][r['tau']]+=1
summary['by_order']={str(N):bc[N] for N in sorted(bc)}
summary['tau_dist']={str(k):v for k,v in sorted(td.items())}
summary['tau_by_order']={str(N):{str(k):v for k,v in sorted(tbn[N].items())} for N in sorted(tbn)}
pickle.dump(rows,open('extra_orders.pkl','wb'))
json.dump(summary,open('extra_orders_summary.json','w'),indent=2)
print(json.dumps(summary,indent=2))
print('total time %.1f'%(time.time()-t0))
