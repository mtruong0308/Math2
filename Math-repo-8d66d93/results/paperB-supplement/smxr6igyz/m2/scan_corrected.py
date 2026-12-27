import json, sys, time
from math import gcd
from rank2_lib import build_A, aut_q, action_tuple, subgroup, compose

Dmax=sys.argv[1] if len(sys.argv)>1 else '600'
forms=json.load(open(f'forms_D{Dmax}.json'))
ag=json.load(open(f'aut_gens_D{Dmax}.json'))
res=[]; t0=time.time()
for D,a,b,c in forms:
    G=((2*a,b),(b,2*c))
    d1,d2,U,V,qs=build_A(G)
    Q=aut_q(d1,d2,qs)
    key=f'{a},{b},{c}'
    Mplus=ag[key]['Mplus']; detmins=ag[key]['detminus']
    mats=[(( -1,0),(0,-1))]
    if Mplus is not None:
        mats.append(((Mplus[0],Mplus[1]),(Mplus[2],Mplus[3])))
    for X in detmins:
        mats.append(((X[0],X[1]),(X[2],X[3])))
    gensA=[]
    for M in mats:
        t=action_tuple(M,G,d1,d2,U,V)
        assert t in Q, ('gen not in Q',a,b,c,M,t)
        gensA.append(t)
    img=subgroup(gensA,d1,d2)
    res.append({'D':D,'f':[a,b,c],'d1':d1,'d2':d2,'Q':len(Q),'img':len(img),'surj':len(img)==len(Q),
                'Mplus':Mplus,'detminus':len(detmins)})
    if len(img)==len(Q) and len(Q)>4:
        print('SURJ LARGE',D,(a,b,c),'Q',len(Q),'img',len(img))
print('elapsed',time.time()-t0,'count',len(res))
json.dump(res,open(f'scan_corrected_D{Dmax}.json','w'),indent=0)
from collections import Counter
print('total',len(res),'surj',sum(1 for x in res if x['surj']),'nonsurj',sum(1 for x in res if not x['surj']))
print('surj Q sizes',Counter(x['Q'] for x in res if x['surj']))
print('nonsurj Q sizes top',Counter(x['Q'] for x in res if not x['surj']).most_common(15))
print('max img',max(x['img'] for x in res), 'max Q surj', max((x['Q'] for x in res if x['surj']),default=None))
