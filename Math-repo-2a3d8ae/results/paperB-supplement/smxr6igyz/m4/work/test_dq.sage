from sage.all import *
import json
classes=json.load(open('work/classes.json'))
G=matrix(ZZ,classes[0]['G']); L=IntegralLattice(G); D=L.discriminant_group()
print('D gens', D.gens())
els=list(D)
print('els', els)
for x in els[:4]:
    print('x',x, type(x), [m for m in dir(x) if not m.startswith('_')][:40])
    for meth in ['q','b','quadratic_form','lift','additive_order']:
        if hasattr(x,meth):
            try: print(' ',meth, getattr(x,meth)())
            except Exception as e: print(' ',meth,'err',e)
print('D gram quad', D.gram_matrix_quadratic())
print('D gram bil', D.gram_matrix_bilinear())
