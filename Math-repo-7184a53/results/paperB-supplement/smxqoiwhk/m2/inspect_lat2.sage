from sage.all import *
import json, time
data=json.load(open('rank15_classes.json'))
G=matrix(ZZ,data[6]['G'])
L=IntegralLattice(G)
print(L.automorphisms.__doc__)
t=time.time()
try:
    A=L.automorphisms()
    print(type(A), A, 'time',time.time()-t)
except Exception as e:
    import traceback; traceback.print_exc()
