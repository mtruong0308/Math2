from sage.all import *
from collections import Counter
exec(open('structure_lib.sage').read())

def action_on_D(G, M):
    L=IntegralLattice(G); D=L.discriminant_group()
    el=list(D)
    lifts=[vector(QQ,list(x.lift())) for x in el]
    def frac_key(v): return tuple((v[i]-v[i].floor()) for i in range(len(v)))
    keys={frac_key(v):i for i,v in enumerate(lifts)}
    perm=[]
    for v in lifts:
        w=M.transpose()*v
        k=frac_key(w)
        if k not in keys: return None
        perm.append(keys[k])
    return perm

print('=== Indefinite rank-3 base models (comparison with accepted synthesis §21) ===')
cases=[
 ('diag(2,2,-2), signature (2,1), Delta_3^1',
  matrix(ZZ,[[2,0,0],[0,2,0],[0,0,-2]]),
  matrix(ZZ,[[0,1,0],[1,0,0],[0,0,1]]),
  Counter({QQ(0):3, QQ(1)/4:3, QQ(1)/2:1, QQ(3)/4:1})),
 ('diag(2,-2,-2), signature (1,2), Delta_3^2',
  matrix(ZZ,[[2,0,0],[0,-2,0],[0,0,-2]]),
  matrix(ZZ,[[1,0,0],[0,0,1],[0,1,0]]),
  Counter({QQ(0):3, QQ(1)/4:1, QQ(1)/2:1, QQ(3)/4:3})),
]
for name,G,M,want in cases:
    assert G.is_symmetric() and abs(G.det())==8
    L=IntegralLattice(G); D=L.discriminant_group()
    qdist=Counter((QQ(x.q())/2) - (QQ(x.q())/2).floor() for x in D)
    print(name)
    print('  invariants',D.invariants(),' q-distribution',dict(qdist))
    assert D.invariants()==(2,2,2) and qdist==want
    assert M*G*M.transpose()==G and M*M==identity_matrix(ZZ,3)
    perm=action_on_D(G,M)
    print('  section matrix',M.rows(),' action on A_L =',perm)
    assert perm is not None and perm!=list(range(8))
print('Indefinite base sections verified. By accepted synthesis §21, every indefinite genus of Delta_3^1 or Delta_3^2 is a singleton and every indefinite lattice splits; in contrast, the definite rank-15 genus below has 9 classes including one non-surjective class.')
print('CERTIFICATE INDEFINITE BASE OK')
