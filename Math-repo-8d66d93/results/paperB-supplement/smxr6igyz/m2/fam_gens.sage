import json, sys
from sage.quadratic_forms.binary_qf import BinaryQF
from sage.all import gcd, ZZ
from sage.matrix.constructor import Matrix
# reuse functions from gen_aut_gens.sage without running main: exec up to forms=json
src=open('gen_aut_gens.sage').read()
src=src[:src.index("forms=json.load")]
exec(src)
bs=[int(x) for x in sys.argv[1:]]
out={}
for b in bs:
    f=BinaryQF([2,b,-b])
    g=gcd(gcd(2,abs(b)),abs(b))
    f0=BinaryQF([2//g,b//g,-b//g])
    M,dm=aut_gens_primitive(f0)
    key=f'2,{b},{-b}'
    out[key]={'g':int(g),'Mplus':[int(x) for x in M.list()] if M is not None else None,
              'detminus':[[int(x) for x in X.list()] for X in dm]}
json.dump(out,open('fam_gens.json','w'))
print('ok',len(out))
