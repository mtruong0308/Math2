from sage.all import *
import json
classes = json.load(open('work/classes.json'))
for c in classes:
    G = matrix(ZZ, c['G'])
    L = IntegralLattice(G)
    D = L.discriminant_group()
    print('---', c['genus'], c['idx'], 'aut', c['aut'], 'roots', c['roots'])
    print('D', D, 'invariants', D.invariants())
    print('D methods', [m for m in dir(D) if 'auto' in m.lower() or 'gram' in m.lower() or 'order' in m.lower() or 'element' in m.lower()][:20])
    try:
        A = D.automorphism_group()
        print('Aut(A,q)', A, A.order() if hasattr(A,'order') else None)
    except Exception as e:
        print('aut err', type(e), e)
    try:
        ag = L.automorphisms()
        print('L aut generators', ag, type(ag))
    except Exception as e:
        print('L aut err', type(e), e)
