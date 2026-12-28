import json
from sage.quadratic_forms.binary_qf import BinaryQF
forms=json.load(open('forms_D600.json'))
res={}
for D,a,b,c in forms:
    f=BinaryQF([a,b,c])
    # reduce f and opposite; use reduced form tuple; for square discriminant reduced_form may not be canonical? use Sage representatives map instead
    try:
        rf=tuple(int(x) for x in f.reduced_form())
        rop=tuple(int(x) for x in BinaryQF([a,-b,c]).reduced_form())
    except Exception as e:
        # square D reduced_form might still work
        print('ERR',D,a,b,c,e); raise
    key=min(rf,rop)
    res[f'{a},{b},{c}']={'red':list(rf),'redop':list(rop),'glkey':list(key)}
json.dump(res,open('canon_gl_D600.json','w'))
print('ok')
