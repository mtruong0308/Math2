from sage.all import *
from sage.quadratic_forms.quadratic_form__neighbors import neighbor_iteration
import json, time
def cartan_E7():
    return matrix(ZZ,[[2,-1,0,0,0,0,0],[-1,2,-1,0,0,0,0],[0,-1,2,-1,0,0,-1],[0,0,-1,2,-1,0,0],[0,0,0,-1,2,-1,0],[0,0,0,0,-1,2,0],[0,0,-1,0,0,0,2]])
A1=matrix(ZZ,[[2]])
G9=block_diagonal_matrix([A1,A1,cartan_E7()])
Q=QuadraticForm(ZZ,G9); mass=Q.conway_mass()
assert mass==QQ(17)/QQ(185794560)
set_random_seed(12345)
res=neighbor_iteration([Q],3,mass=mass,algorithm='random',max_neighbors=500)
data=[]; s=QQ(0)
print('rank 9 seed A1^2 + E7: genus mass =',mass)
for i,R in enumerate(res):
    G=R.matrix(); aut=R.number_of_automorphisms(); roots=len(R.short_vector_list_up_to_length(2)[1])
    s+=QQ(1)/QQ(aut)
    data.append({'idx':i,'G':[[int(x) for x in row] for row in G.rows()],'aut':str(aut),'nroots':int(roots)})
    print('class',i,'nroots',roots,'|O|',aut)
assert s==mass
print('sum 1/|O| =',s,'EQUAL:',s==mass)
json.dump(data,open('rank9_grams.json','w'))
print('wrote rank9_grams.json with',len(data),'classes')
