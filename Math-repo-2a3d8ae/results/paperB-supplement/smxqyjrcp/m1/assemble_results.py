import json, math
from collections import Counter
from fractions import Fraction
import lib17 as L

m4=json.load(open('fullroot_m1234.json'))
part=json.load(open('m5678_partial.json'))
rem=json.load(open('m8_remaining_mass.json'))
types5678=[]
for r in part: types5678.append(r)
for r in rem:
    types5678.append(dict(comps=r['comps'], m=r['m'], detR=r['detR'], nfullH=r['nfullH'],
                          isoH=r['isoH'], S=r['S'], Out=r['Out'], W=r['W'], roots=r['roots'], records=[]))
alltypes=[]
for m in [5,6,7,8]:
    alltypes += [tuple(t[0]) for t in L.enumerate_ADE_types(23,8*m*m) if t[2]==m]
assert len(types5678)==191 and set(tuple(r['comps']) for r in types5678)==set(alltypes)
types5678.sort(key=lambda r:(r['m'],tuple(r['comps'])))
records5678=[]
for r in types5678:
    for rec in r.get('records',[]):
        rec['type_index']=len(records5678); records5678.append(rec)
assert len(records5678)==30
recs=[]; types=[]
for r in m4['types']: types.append(r)
for r in types5678: types.append(r)
for rec in m4['records']:
    rec=dict(rec); rec['type_index']=len(recs); recs.append(rec)
for rec in records5678:
    rec=dict(rec); rec['type_index']=len(recs); recs.append(rec)
assert len(recs)==92
out=dict(records=recs, types=types)
json.dump(out, open('fullroot_det_le_512.json','w'))
print("assembled fullroot_det_le_512.json: types",len(types),"records",len(recs))
print("statuses",dict(Counter(r['status'] for r in recs)))
print("by m", {m:dict(Counter(r['status'] for r in recs if r['m']==m)) for m in range(1,9)})
mass=sum((Fraction(r['OL'])**-1 for r in recs), Fraction(0))
print("mass", float(mass), mass)
