from sage.all import *
import json, time
exec(open('/workspace/nucleus/work/projects/p-c6a1dcc3e5bb4da2af0a733bdeb9dfe5/repo/.ultramath/smxqoiwhk/m2/structure_lib.sage').read())
data=json.load(open('rank17_test100.json'))
for i,d in enumerate(data):
    G=matrix(ZZ,d['G']); t=time.time()
    roots,simple,C,B=root_simple_data(G)
    comps=components_of_C(C)
    types=[]
    for comp in comps:
        Csub=C.matrix_from_rows_and_columns(comp,comp)
        types.append(ade_type_from_cartan(Csub))
    types=sorted([t[0] for t in types])
    print(i,'roots',len(roots),'rankR',len(simple),'types',types,'time',round(time.time()-t,3),flush=True)
