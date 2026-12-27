from sage.all import *
import json
classes=json.load(open('work/classes.json'))
for c in classes:
    G=matrix(ZZ,c['G']); L=IntegralLattice(G); D=L.discriminant_group()
    print('---',c['genus'],c['idx'],'inv',D.invariants())
    print('gens',D.gens())
    els=list(D)
    print('nel',len(els))
    for x in els: print(x, 'lift', x.lift(), 'q', x.q())
    print('q all', [x.q() for x in els])
