from sage.all import *
import json,time
exec(open('/workspace/nucleus/work/projects/p-c6a1dcc3e5bb4da2af0a733bdeb9dfe5/repo/.ultramath/smxqoiwhk/m2/structure_lib.sage').read())
def W_order(types):
    w=1
    for typ,rank in types:
        if typ.startswith('A'): w*=factorial(rank+1)
        elif typ.startswith('D'): w*=2**(rank-1)*factorial(rank)
        elif typ=='E6': w*=51840
        elif typ=='E7': w*=2903040
        elif typ=='E8': w*=696729600
        else: raise RuntimeError(typ)
    return w
data=json.load(open('rank17_test100.json'))
print('n=',len(data),flush=True)
for idx,d in enumerate(data):
    G=matrix(ZZ,d['G'])
    t=time.time()
    info=analyze_class(G)
    dt=time.time()-t
    types=info['types']; W=W_order(types)
    full = info['rankR']==17
    out=info.get('out_order'); stab=info.get('stab_order'); action=info.get('action_nonTrivial')
    print(idx,'roots',info['nroots'],'rankR',info['rankR'],'types',[x[0] for x in types],'full',full,'Out',out,'stab',stab,'nonTrivAct',action,'W',W, 'W*stab', (W*stab if full else None),'sageaut',d['aut'],'time',round(dt,2),flush=True)
