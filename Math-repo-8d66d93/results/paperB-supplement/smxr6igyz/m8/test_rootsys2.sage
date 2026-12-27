from sage.all import *
W = WeylGroup(['E',6], prefix='s')
print(type(W), W.order())
print([m for m in dir(W) if 'auto' in m or 'isom' in m or 'matrix' in m or 'cartan' in m])
try:
    print('cartan', W.cartan_type())
except Exception as e: print(e)
try:
    A = W.automorphism_group()
    print('aut', A, A.order(), A.gens())
except Exception as e: print('err', e)
# Try matrices of simple reflections in root space
for i in range(1,7):
    print(i, W.simple_reflection(i).matrix())
