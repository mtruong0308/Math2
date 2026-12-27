from sage.all import *
import json, time
data=json.load(open('rank15_classes.json'))
G=matrix(ZZ,data[6]['G'])
L=IntegralLattice(G)
D=L.discriminant_group()
el=list(D)
lifts=[vector(QQ,x.lift()) for x in el]
def frac_key(v): return tuple((v[i]-v[i].floor()) for i in range(len(v)))
keys={frac_key(v):i for i,v in enumerate(lifts)}
A=L.orthogonal_group(); gens=A.gens()
for i,g in enumerate(gens):
    M=matrix(QQ,g.matrix())
    res={}
    for mode in ['Mv','Mtv']:
        perm=[]; ok=True
        for v in lifts:
            w = M*v if mode=='Mv' else M.T*v
            k=frac_key(w)
            if k not in keys: ok=False; break
            perm.append(keys[k])
        res[mode]=(ok, perm if ok else None)
    print('gen',i,res)
