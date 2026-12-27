from sage.all import *
import json
classes=json.load(open('work/classes.json'))
G=matrix(ZZ,classes[2]['G']); D=IntegralLattice(G).discriminant_group()
x=list(D)[5]
print(x, type(x))
for m in ['vector','additive_order','q','lift']:
    try: print(m, getattr(x,m)())
    except Exception as e: print(m,'err',e)
try: print('tuple', tuple(x))
except Exception as e: print('tuple err',e)
try: print('list', list(x))
except Exception as e: print('list err',e)
try: print('len', len(x), x[0], x[1])
except Exception as e: print('getitem err',e)
print('x+x', x+x, 'is in els', (x+x) in list(D))
