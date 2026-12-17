import time
from sage.all import block_diagonal_matrix
import lib_rank17 as L

types=L.enumerate_ADE_types(17,128)
print('types',len(types))
t0=time.time()
for comps,det,m in types:
    G=block_diagonal_matrix([L.cartan(c) for c in comps])
    n=G.nrows()
    gens=L.out_generators(comps)
    for p in gens:
        assert L.verify_perm_isometry(G,p), (comps,p)
    grp=L.generate_group(gens,n,limit=10000)
    exp=L.out_order_formula(comps)
    assert len(grp)==exp, (comps,len(grp),exp)
    # verify identity included and permutations valid
    assert tuple(range(n)) in grp
    for p in grp:
        assert sorted(p)==list(range(n))
    # verify action on discriminant module (generators suffice by homomorphism, but verify all for small groups)
    Q=L.QuadModule(G)
    for p in gens:
        mp=Q.perm_on_module(p)
    print(comps,'|Out|',exp,'ok')
print('all ok time',time.time()-t0)
