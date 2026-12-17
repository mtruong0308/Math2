from sage.all import *
import json
classes = json.load(open('work/classes.json'))
G = matrix(ZZ, classes[0]['G'])
Q = QuadraticForm(ZZ, G)
print([m for m in dir(Q) if 'disc' in m.lower() or 'dual' in m.lower() or 'auto' in m.lower()])
try:
    D = Q.discriminant_group()
    print('D', D, type(D))
    print('invariants', D.invariants())
except Exception as e:
    print('err', type(e), e)
# Try IntegralLattice
L = IntegralLattice(G)
print([m for m in dir(L) if 'disc' in m.lower() or 'dual' in m.lower() or 'auto' in m.lower()])
try:
    D2 = L.discriminant_group()
    print('D2', D2)
except Exception as e:
    print('err2', type(e), e)
