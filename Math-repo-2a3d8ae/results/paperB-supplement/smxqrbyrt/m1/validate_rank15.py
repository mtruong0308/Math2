import time
from collections import Counter
from fractions import Fraction
from sage.all import block_diagonal_matrix, IntegralLattice
import lib_rank17 as L

# Delta_3^2 target from A1 + D6 (rank 7, det 8), positive definite
G_D32 = block_diagonal_matrix([L.cartan_A(1), L.cartan_D(6)])
Q_D32 = L.QuadModule(G_D32)
print('Delta32 target inv', Q_D32.invariants, 'qdist', Q_D32.qdist)
assert Q_D32.qdist == Counter({Fraction(0):3, Fraction(1,4):1, Fraction(1,2):1, Fraction(3,4):3})

def gram_of(comps):
    return block_diagonal_matrix([L.cartan(c) for c in comps])

def fullroot_root_count(comps, G, Q, H):
    R = IntegralLattice(G)
    if len(H) == 1:
        return L.roots_count_R(comps)
    gluing = [L.key_to_qq(Q.keys[h]) for h in H if h != 0]
    LL = R.overlattice(gluing)
    assert LL.determinant() == 8
    gm = LL.gram_matrix()
    assert all(gm[i,i] % 2 == 0 for i in range(gm.nrows()))
    return len(LL.short_vectors(3)[2])

def analyze_type(comps, det, m, G, Q, full_HS, target):
    n = G.nrows()
    gens = L.out_generators(comps)
    grp = L.generate_group(gens, n, limit=10000)
    assert len(grp) == L.out_order_formula(comps)
    mp_list = [Q.perm_on_module(p) for p in grp]
    full_set = set(full_HS)
    remaining = set(full_HS)
    orbits = []
    while remaining:
        H0 = next(iter(remaining))
        orbit = {frozenset(mp[h] for h in H0) for mp in mp_list}
        assert orbit <= full_set
        rep = min(orbit, key=lambda H: tuple(sorted(H)))
        remaining -= orbit
        S = [pidx for pidx,mp in enumerate(mp_list) if frozenset(mp[h] for h in rep)==rep]
        assert len(S)*len(orbit)==len(grp)
        addQ,qQ,reps,cosets,coset_of,Hperp = Q.quotient(rep)
        assert L.module_isometry_exists(addQ,qQ,target.add,target.q)
        sigmas=[]; invol=0
        for pidx in S:
            mp=mp_list[pidx]
            sigma=tuple(coset_of[mp[reps[cid]]] for cid in range(8))
            assert sorted(sigma)==list(range(8))
            for i in range(8):
                assert qQ[sigma[i]]==qQ[i]
            sigmas.append(sigma)
            if sigma!=tuple(range(8)) and L.perm_order(grp[pidx])==2:
                invol+=1
        img=len(set(sigmas))
        rec=dict(comps=comps,det=det,m=m,out=len(grp),stab=len(S),orbit_size=len(orbit),img=img,
                 inv=invol,split=(img==2 and invol>0),roots=L.roots_count_R(comps),H=tuple(sorted(rep)),
                 glue=[Q.keys[h] for h in sorted(rep) if h!=0])
        orbits.append(rec)
    return orbits

types=L.enumerate_ADE_types(15,128)
print('num types rank15',len(types))
allorb=[]; tot_full=0
for comps,det,m in types:
    G=gram_of(comps); Q=L.QuadModule(G)
    subs=Q.isotropic_subgroups(m)
    delta=[]
    for H in subs:
        addQ,qQ,reps,cosets,coset_of,Hperp=Q.quotient(H)
        if Counter(qQ)!=Q_D32.qdist: continue
        if L.module_isometry_exists(addQ,qQ,Q_D32.add,Q_D32.q):
            delta.append(H)
    full=[]
    for H in delta:
        if fullroot_root_count(comps,G,Q,H)==L.roots_count_R(comps):
            full.append(H)
    tot_full+=len(full)
    if full:
        orbs=analyze_type(comps,det,m,G,Q,full,Q_D32)
        for o in orbs:
            allorb.append(o)
            print('ORBIT',len(allorb)-1,o['comps'],'det',det,'m',m,'orbit_size',o['orbit_size'],'stab',o['stab'],'img',o['img'],'inv',o['inv'],'split',o['split'])
    print('TYPE',comps,'det',det,'m',m,'iso',len(subs),'delta',len(delta),'full',len(full),flush=True)
print('TOTAL fullH',tot_full,'orbits',len(allorb))
print('non-surj orbits',sum(1 for o in allorb if o['img']==1))
print('surj split',sum(1 for o in allorb if o['img']==2 and o['split']))
print('surj nonsplit',sum(1 for o in allorb if o['img']==2 and not o['split']))
for i,o in enumerate(allorb):
    if o['img']==1:
        print('NONSURJ ORBIT',i,o['comps'],'orbit_size',o['orbit_size'],'stab',o['stab'],'roots',o['roots'],'glue',o['glue'])
