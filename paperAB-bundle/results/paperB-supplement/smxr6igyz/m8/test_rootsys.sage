from sage.all import *
R = RootSystem(['E',6])
print(type(R), R.cartan_type())
try:
    G = R.automorphism_group()
    print('aut group', G, type(G))
    print(G.gens())
except Exception as e:
    print('err aut', e)
try:
    W = R.weyl_group()
    print('weyl', W, W.order())
except Exception as e:
    print('err weyl', e)
try:
    L = R.root_lattice()
    print('root lattice', L, type(L))
    print([m for m in dir(L) if 'auto' in m or 'isom' in m])
except Exception as e:
    print('err L', e)
