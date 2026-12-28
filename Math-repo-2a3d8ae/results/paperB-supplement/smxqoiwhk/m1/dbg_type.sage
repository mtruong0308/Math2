from sage.all import *
from collections import Counter
exec(open('lib_lattice.sage').read())
comps=['A1','D6','D8']; G=gram_of(comps); R=IntegralLattice(G)
D,keys=disc_keys(R); idx={k:i for i,k in enumerate(keys)}
iso=[k for k in keys if qval_key(k,G)==0]
zero=tuple(QQ(0) for _ in range(len(keys[0])))
print('keys',len(keys),'iso',len(iso))
for h in iso:
    if h==zero: continue
    Hperp=[k for k in keys if QQ(inner_G(k,G,h)).denominator()==1]
    used=set(); reps=[]
    for k in Hperp:
        if k in used: continue
        reps.append(k); used.add(k); used.add(add_key(k,h))
    qd=Counter(qval_key(k,G) for k in reps)
    L=R.overlattice([vector(QQ,h)])
    # verify L is even and det8
    print('h',h,'Hperp',len(Hperp),'qd',dict(qd),'det',L.determinant(),'even',L.is_even())
    # inspect L discriminant directly
    DL=L.discriminant_group()
    print('   DL inv',DL.invariants(),'q',dict(Counter(x.q() for x in DL)))
