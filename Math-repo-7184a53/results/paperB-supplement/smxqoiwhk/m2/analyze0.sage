exec(open('structure_lib.sage').read())
import json, time
from collections import Counter
data=json.load(open('rank15_classes.json'))
G=matrix(ZZ,data[0]['G'])
L=IntegralLattice(G)
D=L.discriminant_group()
el=list(D)
lifts=[vector(QQ,list(x.lift())) for x in el]
def frac_key(v): return tuple((v[i]-v[i].floor()) for i in range(len(v)))
keys={frac_key(v):i for i,v in enumerate(lifts)}
print('D card',D.cardinality(),'inv',D.invariants())
print('q counter',Counter(x.q() for x in el))
print('elements:')
for i,x in enumerate(el):
    print(i,x,'q',x.q(),'lift',x.lift())
t=time.time(); A=L.orthogonal_group(); print('grp time',time.time()-t,'ngens',len(A.gens()),'sage aut',data[0]['aut'])
for i,g in enumerate(A.gens()):
    M=matrix(QQ,g.matrix())
    # action on D: w = M^T v
    perm=[]; ok=True
    for v in lifts:
        w=M.T*v
        k=frac_key(w)
        if k not in keys: ok=False; break
        perm.append(keys[k])
    print('gen',i,'ok',ok,'nontriv',perm!=list(range(len(el))) if ok else None,'perm',perm if ok else None, 'det',M.det())
    print('  M=',M)
