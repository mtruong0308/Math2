from sage.all import *
import lib17 as L, time
from isotropic_general import isotropic_subgroups_general
for comps,m in [(('A1','D6','D8'),2),(('A1','D4','D10','E8'),2),(('A17','D6'),3),(('A1','D4','D8','D10'),4),(('A1','A1','A1','D6','E7','E7'),4)]:
    G=block_diagonal_matrix([L.cartan(c) for c in comps])
    Q=L.QuadModule(G)
    t=time.time(); g=isotropic_subgroups_general(Q,m); t1=time.time()-t
    t=time.time(); o=Q.isotropic_subgroups(m) if m<=4 else None; t2=time.time()-t if o is not None else None
    print(comps,m,len(g),len(o) if o is not None else '-', 'equal', (set(g)==set(o)) if o is not None else '-', 'times',t1,t2)
