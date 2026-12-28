from sage.all import *
import json
classes=json.load(open('work/classes.json'))
G=matrix(ZZ,classes[0]['G']); D=IntegralLattice(G).discriminant_group()
x=list(D)[1]; q=x.q()
print('q',q,'lift',q.lift(),type(q.lift()))
print('parent',q.parent())
print('list of qmods?')
try: print('lift QQ', QQ(q.lift()))
except Exception as e: print(e)
