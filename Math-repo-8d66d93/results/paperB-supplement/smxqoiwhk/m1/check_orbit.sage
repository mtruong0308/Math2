from sage.all import *
from collections import Counter
exec(open('lib_lattice.sage').read())
comps=['A1','D6','D8']; G=gram_of(comps); R=IntegralLattice(G)
D,keys=disc_keys(R); idx={k:i for i,k in enumerate(keys)}
iso=[k for k in keys if qval_key(k,G)==0]
# Out generators
n=15
P6=embed_block(n,1,diag_inv_D(6)); P8=embed_block(n,7,diag_inv_D(8))
outs=[identity_matrix(ZZ,n)]
for A in [identity_matrix(ZZ,n),P6]:
    for B in [identity_matrix(ZZ,n),P8]:
        M=A*B
        if M not in outs: outs.append(M)
print('Out size',len(outs))
def act(k,P): return matvec_row(k,P)
zero=tuple(QQ(0) for _ in range(n))
# orbits of iso
seen=set(); orbits=[]
for h in iso:
    if h in seen: continue
    orb=set(act(h,P) for P in outs)
    orbits.append(orb); seen|=orb
print('orbits sizes', [len(o) for o in orbits])
for o in orbits:
    print('orbit:')
    for h in sorted(o):
        print('  ',h)
