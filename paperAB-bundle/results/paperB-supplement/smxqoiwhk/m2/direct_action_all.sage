import json
from sage.all import *
data=json.load(open('rank15_classes.json'))
for d in data:
    G=matrix(ZZ,d['G']); idx=d['idx']
    L=IntegralLattice(G); D=L.discriminant_group(); el=list(D)
    lifts=[vector(QQ,list(x.lift())) for x in el]
    def frac_key(v): return tuple((v[i]-v[i].floor()) for i in range(len(v)))
    keys={frac_key(v):i for i,v in enumerate(lifts)}
    A=L.orthogonal_group(); gens=A.gens()
    nontriv_count=0; perms=[]
    for g in gens:
        M=matrix(QQ,g.matrix())
        perm=[]
        ok=True
        for v in lifts:
            w=M.transpose()*v
            k=frac_key(w)
            if k not in keys: ok=False; break
            perm.append(keys[k])
        if not ok:
            print('class',idx,'generator fails to preserve D!'); break
        if perm!=list(range(len(el))):
            nontriv_count+=1; perms.append(perm)
    print('class',idx,'ngens',len(gens),'nontriv_gens',nontriv_count,'perms',perms)
