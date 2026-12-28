from sage.all import *
import lib17 as L, time
from isotropic_general import isotropic_subgroups_general
for comps in [('A1','A1','A1','A1','A1','D6','D12'), ('A1','A1','A1','A1','A1','A1','A1','D4','D4')]:
    # check rank/det
    rk=sum(L.component_info(c)[0] for c in comps); det=1
    for c in comps: det*=L.component_info(c)[1]
    print(comps,"rank",rk,"det",det,flush=True)
    if rk!=23 or det!=512: continue
    G=block_diagonal_matrix([L.cartan(c) for c in comps])
    t=time.time(); Q=L.QuadModule(G); print("  Q time",time.time()-t, "N",Q.N, flush=True)
    t=time.time(); iso=isotropic_subgroups_general(Q,8); print("  iso8",len(iso),"time",time.time()-t,flush=True)
    break
