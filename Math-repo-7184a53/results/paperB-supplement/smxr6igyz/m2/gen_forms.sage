from sage.quadratic_forms.binary_qf import BinaryQF_reduced_representatives
import json, sys
Dmax=int(sys.argv[1]) if len(sys.argv)>1 else 100
out=[]
for D in range(1,Dmax+1):
    if D%4 not in (0,1): continue
    try:
        reps=BinaryQF_reduced_representatives(D, primitive_only=False, proper=True)
    except Exception as e:
        print('ERR',D,e); continue
    for f in reps:
        a,b,c=[int(x) for x in f]
        out.append([D,a,b,c])
json.dump(out, open(f'forms_D{Dmax}.json','w'))
print('total forms',len(out))
