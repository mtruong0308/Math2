import json
from sage.quadratic_forms.binary_qf import BinaryQF
forms=json.load(open('forms_D600.json'))
fixed=0; bad=0
pairs=[]
for D,a,b,c in forms:
    f=BinaryQF([a,b,c]); fop=BinaryQF([a,-b,c])
    eq=bool(f.is_equivalent(fop,proper=True))
    if eq: fixed+=1
print('forms',len(forms),'ambiguous',fixed,'GL',(len(forms)+fixed)//2)
