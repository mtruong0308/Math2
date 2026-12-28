from sage.all import *
import json, time
data=json.load(open('rank15_classes.json'))
G=matrix(ZZ,data[6]['G'])
L=IntegralLattice(G)
D=L.discriminant_group()
el=list(D)
lifts=[vector(QQ,x.lift()) for x in el]
# map fractional part mod 1 to index
def frac_key(v):
    return tuple((v[i]-v[i].floor()) for i in range(len(v)))
keys={frac_key(v):i for i,v in enumerate(lifts)}
print('keys',len(keys))
t=time.time(); A=L.orthogonal_group(); print('grp time',time.time()-t)
gens=A.gens()
for i,g in enumerate(gens):
    M=matrix(QQ,g.matrix())
    print('gen',i,'M^T G M == G?', M.T*G*M==G, ' M G M^T==G?', M*G*M.T==G)
    for mode in ['Mv','Mtv']:
        perm=[]
        ok=True
        for v in lifts:
            w = M*v if mode=='Mv' else M.T*v
            k=frac_key(w)
            if k not in keys: ok=False; break
            perm.append(keys[k])
        if ok:
            nontriv = perm != list(range(len(el)))
            print('  mode',mode,'ok nontriv',nontriv,'perm',perm)
        break
