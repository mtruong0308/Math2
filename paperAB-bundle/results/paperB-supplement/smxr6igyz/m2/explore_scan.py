import json, sys, time
from rank2_lib import analyze_form
Dmax=int(sys.argv[1]) if len(sys.argv)>1 else 100
forms=json.load(open(f'forms_D{Dmax}.json'))
res=[]
t0=time.time()
for D,a,b,c in forms:
    r=analyze_form((a,b,c))
    res.append({'D':D,'f':[a,b,c],'lam':r['lam'],'delta':r['delta'],
                'd1':r['d1'],'d2':r['d2'],'Q':r['Qsize'],'img':r['imgsize'],'surj':r['surj']})
    if not r['surj']:
        print('NONSURJ',D,(a,b,c),'lam',r['lam'],'delta',r['delta'],'d',r['d1'],r['d2'],'Q',r['Qsize'],'img',r['imgsize'])
print('elapsed',time.time()-t0,'count',len(res))
json.dump(res,open(f'scan_D{Dmax}.json','w'),indent=0)
from collections import Counter
print('total',len(res),'surj',sum(1 for x in res if x['surj']),'nonsurj',sum(1 for x in res if not x['surj']))
