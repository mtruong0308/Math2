from sage.all import *
from sage.quadratic_forms.quadratic_form__neighbors import neighbor_iteration
import json, time

def bd(*Ms):
    n=sum(M.nrows() for M in Ms)
    B=matrix(ZZ,n,n,0); s=0
    for M in Ms:
        r=M.nrows(); B[s:s+r,s:s+r]=M; s+=r
    return B

A1=matrix(ZZ,[[2]])
E7=RootSystem(['E',7]).cartan_matrix()
E8=RootSystem(['E',8]).cartan_matrix()
G17=bd(A1,A1,E7,E8)
print('G17 rank',G17.nrows(),'det',G17.det())
Q=QuadraticForm(ZZ,G17)
mass=Q.conway_mass()
print('mass',mass, float(mass), flush=True)
t=time.time()
print('aut seed computing...', flush=True)
aut=Q.number_of_automorphisms()
print('aut seed',aut,'time',time.time()-t, flush=True)
print('starting neighbor_iteration', flush=True)
t=time.time()
res=neighbor_iteration([Q],3,mass=mass,algorithm='random',max_neighbors=300,verbose=True,max_classes=200)
print('found',len(res),'in',time.time()-t, flush=True)
s=QQ(0)
for i,R in enumerate(res):
    au=R.number_of_automorphisms(); s+=QQ(1)/au
    print(i, 'aut',au,'roots',len(R.short_vector_list_up_to_length(2)[1]), flush=True)
print('sum',s,'mass',mass,'eq',s==mass)
