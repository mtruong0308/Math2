from sage.all import *
from sage.quadratic_forms.quadratic_form__neighbors import neighbor_iteration

def cartan_A(n):
    M = matrix(ZZ, n, n, 0)
    for i in range(n): M[i,i] = 2
    for i in range(n-1): M[i,i+1] = M[i+1,i] = -1
    return M
def cartan_E(n):
    if n == 6:
        G=[[2,0,-1,0,0,0],[0,2,0,-1,0,0],[-1,0,2,-1,0,0],[0,-1,-1,2,-1,0],[0,0,0,-1,2,-1],[0,0,0,0,-1,2]]
    return matrix(ZZ,G)
A8=cartan_A(8); E6A2=block_diagonal_matrix([cartan_E(6),cartan_A(2)])
for p in [2,5]:
  for name,G in [('cyc',A8),('hyp',E6A2)]:
    set_random_seed(20261217+p)
    Q=QuadraticForm(ZZ,G); mass=Q.conway_mass()
    res=neighbor_iteration([Q],p,mass=mass,algorithm='random',max_neighbors=500)
    auts=sorted([int(R.automorphism_group().order()) for R in res])
    roots=sorted([int(len(R.short_vector_list_up_to_length(2)[1])) for R in res])
    s=sum(QQ(1)/QQ(a) for a in auts)
    print('p',p,name,'n',len(res),'aut',auts,'roots',roots,'mass_ok',s==mass)
