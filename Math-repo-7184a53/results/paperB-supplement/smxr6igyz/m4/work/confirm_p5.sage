from sage.all import *
from sage.quadratic_forms.quadratic_form__neighbors import neighbor_iteration
E8=matrix(ZZ,[[2,-1,0,0,0,0,0,0],[-1,2,-1,0,0,0,0,0],[0,-1,2,-1,0,0,0,-1],[0,0,-1,2,-1,0,0,0],[0,0,0,-1,2,-1,0,0],[0,0,0,0,-1,2,-1,0],[0,0,0,0,0,-1,2,0],[0,0,-1,0,0,0,0,2]])
v=vector(ZZ,[1,0,1,0,0,0,0,0]); form=[sum(v[j]*E8[j,i] for j in range(8)) for i in range(8)]
M=matrix(ZZ,[form+[-3]]); K=M.right_kernel().basis_matrix(); B=matrix(ZZ,8,8,[list(K.row(i)[:8]) for i in range(8)])
G84=B*E8*B.transpose()
for p in [2,5,7]:
    set_random_seed(20261217+p)
    Q=QuadraticForm(ZZ,G84); mass=Q.conway_mass()
    res=neighbor_iteration([Q],p,mass=mass,algorithm='random',max_neighbors=500)
    auts=sorted(int(R.automorphism_group().order()) for R in res)
    s=sum(QQ(1)/QQ(a) for a in auts)
    print('cyc_a2 p',p,'classes',len(res),'auts',auts,'mass_ok',s==mass)
