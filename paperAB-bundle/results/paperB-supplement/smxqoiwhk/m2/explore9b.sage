exec(open('structure_lib.sage').read())
from sage.all import *
from sage.quadratic_forms.quadratic_form__neighbors import neighbor_iteration
import json, time
def cartan_E7():
    return matrix(ZZ,[[2,-1,0,0,0,0,0],[-1,2,-1,0,0,0,0],[0,-1,2,-1,0,0,-1],[0,0,-1,2,-1,0,0],[0,0,0,-1,2,-1,0],[0,0,0,0,-1,2,0],[0,0,-1,0,0,0,2]])
A1=matrix(ZZ,[[2]])
G9=block_diagonal_matrix([A1,A1,cartan_E7()])
Q=QuadraticForm(ZZ,G9); mass=Q.conway_mass()
set_random_seed(12345)
res=neighbor_iteration([Q],3,mass=mass,algorithm='random',max_neighbors=500)
data=[]
for i,R in enumerate(res):
    G=R.matrix(); aut=R.number_of_automorphisms(); roots=len(R.short_vector_list_up_to_length(2)[1])
    data.append({'idx':i,'G':[[int(x) for x in row] for row in G.rows()],'aut':str(aut),'nroots':int(roots)})
json.dump(data,open('rank9_grams.json','w'))
for d in data:
    G=matrix(ZZ,d['G'])
    info=analyze_class(G)
    print('class',d['idx'],'nroots',d['nroots'],'aut',d['aut'],'types',info['types'],'rankR',info['rankR'],'|Out|',info.get('out_order'),'|Stab|',info.get('stab_order'),'actnon',info.get('action_nonTrivial'),'H',info.get('H'),'Horder',info.get('H_order'))
