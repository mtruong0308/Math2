exec(open('structure_lib.sage').read())
from sage.all import *
from collections import Counter
GK=matrix(ZZ,[[8,-2],[-2,4]])
QK=QuadraticForm(ZZ,GK)
print('autK',QK.number_of_automorphisms())
print('roots K',QK.short_vector_list_up_to_length(4)[1:4] if False else '')
LK=IntegralLattice(GK)
Gp=LK.orthogonal_group()
print('gens',len(Gp.gens()))
for g in Gp.gens(): print(matrix(g.matrix()))
AK=LK.discriminant_group()
print('AK gens',AK.gens(),'inv',AK.invariants())
for x in AK: print(x,'q',x.q(),'lift',x.lift())
# action of gens on AK
el=list(AK); lifts=[vector(QQ,list(x.lift())) for x in el]
def frac_key(v): return tuple((v[i]-v[i].floor()) for i in range(len(v)))
keys={frac_key(v):i for i,v in enumerate(lifts)}
for i,g in enumerate(Gp.gens()):
    M=matrix(QQ,g.matrix())
    perm=[]
    for v in lifts:
        w=M.T*v
        k=frac_key(w)
        if k not in keys: perm=None; break
        perm.append(keys[k])
    print('gen',i,'perm',perm)
