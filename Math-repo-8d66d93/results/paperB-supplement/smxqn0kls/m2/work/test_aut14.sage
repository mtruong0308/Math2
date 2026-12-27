from common import *
import time
G=D(14)
Q=QuadraticForm(ZZ,G)
t=time.time()
print("num aut", Q.number_of_automorphisms(), "time", time.time()-t, flush=True)
t=time.time()
A=Q.automorphism_group()
print("got group type", type(A), "time", time.time()-t, flush=True)
t=time.time()
gens=A.gens()
print("ngens", len(gens), "time", time.time()-t, flush=True)
for g in gens[:5]:
    print(g.matrix(), flush=True)
