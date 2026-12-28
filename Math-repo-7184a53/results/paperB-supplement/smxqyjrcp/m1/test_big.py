from sage.all import *
import lib17 as L, time
from analyze_lib import norm2_classes
from isotropic_general import isotropic_subgroups_general
for comps in [('A1','A1','A1','D4','D8','D8'), ('A1','A1','A1','D10','D10'), ('A1','D6','D16')]:
    G=block_diagonal_matrix([L.cartan(c) for c in comps])
    t=time.time(); Q=L.QuadModule(G); print(comps,"QuadModule",G.det(),time.time()-t,flush=True)
    t=time.time(); S=norm2_classes(G,Q); print("  norm2 |S|",len(S),"time",time.time()-t,flush=True)
    if G.det()==512:
        t=time.time(); iso=isotropic_subgroups_general(Q,8); print("  iso8",len(iso),"time",time.time()-t,flush=True)
