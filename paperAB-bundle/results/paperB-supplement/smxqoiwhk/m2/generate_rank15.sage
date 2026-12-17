from sage.all import *
from sage.quadratic_forms.quadratic_form__neighbors import neighbor_iteration
import json, time
exec(open('rank15_common.sage').read())

Q = QuadraticForm(ZZ, G15_SEED)
mass = Q.conway_mass()
assert mass == QQ(3773551)/QQ(385648863215616000)
set_random_seed(1)
t=time.time()
res = neighbor_iteration([Q], 3, mass=mass, algorithm='random', max_neighbors=200)
print('neighbor_iteration p=3 found', len(res), 'classes in', round(time.time()-t,3), 's')
data=[]
s=QQ(0)
for i,R in enumerate(res):
    G=R.matrix()
    aut=R.number_of_automorphisms()
    roots=len(R.short_vector_list_up_to_length(2)[1])
    s += QQ(1)/QQ(aut)
    data.append({'idx':i,'aut':str(aut),'nroots':int(roots),'G':[[int(x) for x in row] for row in G.rows()]})
    print('class',i,'nroots',roots,'|O|',aut)
print('sum 1/|O| =',s)
print('mass       =',mass)
print('EQUAL:',s==mass)
assert s==mass
with open('rank15_grams.json','w') as f:
    json.dump(data,f)
print('wrote rank15_grams.json with',len(data),'classes')
