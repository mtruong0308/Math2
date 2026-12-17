from sage.all import *
from collections import Counter
import time
exec(open('search_all_small.sage').read())
types=[('A1','A1','A1','A1','A1','D5','D5'),
       ('A1','A1','A1','A3','A3','D6'),
       ('A1','A1','A1','D4','D4','D4'),
       ('A1','A1','A3','A3','A7'),
       ('A1','A3','A3','A3','D5'),
       ('A1','A3','A3','D4','D4')]
specials=[]
for comps in types:
    G=gram_of(comps); n=G.nrows(); R=IntegralLattice(G)
    det=int(G.det()); m=int(round((det//8)**0.5))
    t=time.time(); outs,trunc=out_group(comps,G,limit=50000)
    if trunc: print('SKIP',comps,'Out>=50000',flush=True); continue
    D,keys=disc_keys(R)
    subs=all_isotropic_subgroups(keys,G,m,add_key)
    rc=roots_count_R(comps)
    stats=Counter(); fulls=[]
    for H in subs:
        res=analyze_H(comps,H,G,R,keys,None,outs,rc)
        if res is None: stats['notdelta']+=1; continue
        stats['delta']+=1
        if res['fullroot']:
            stats['full']+=1
            fulls.append((res['stab_size'],res['action_trivial'],res['invol_nontriv'],len(H)))
            if res['action_trivial'] or res['invol_nontriv']==0:
                specials.append((comps,H,res))
        else:
            stats['nonfull']+=1
    print(comps,'det',det,'m',m,'|Out|',len(outs),'#keys',len(keys),'#isoSubs',len(subs),'stats',dict(stats),'full_outcomes',fulls,'time',round(time.time()-t,2),flush=True)
print('SPECIAL FULL-ROOT CANDIDATES:',len(specials))
for comps,H,res in specials[:20]:
    print('**',comps,'stab',res['stab_size'],'acttriv',res['action_trivial'],'invol',res['invol_nontriv'],'roots',res['nroots'])
