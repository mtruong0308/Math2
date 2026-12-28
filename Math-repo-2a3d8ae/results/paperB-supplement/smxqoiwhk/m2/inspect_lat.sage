from sage.all import *
import json
data=json.load(open('rank15_classes.json'))
G=matrix(ZZ,data[6]['G'])  # seed A1+D6+E8
L=IntegralLattice(G)
print(type(L))
print([a for a in dir(L) if 'auto' in a.lower() or 'isom' in a.lower() or 'disc' in a.lower() or 'gram' in a.lower()])
D=L.discriminant_group()
print('D type',type(D),'card',D.cardinality(),'gens',D.gens())
# try automorphism_group
import time
t=time.time()
try:
    A=L.automorphism_group()
    print('aut group',A,'time',time.time()-t)
    print('gens',A.gens())
except Exception as e:
    import traceback; traceback.print_exc()
