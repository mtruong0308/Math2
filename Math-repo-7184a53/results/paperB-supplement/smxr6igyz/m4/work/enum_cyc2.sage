from sage.all import *
from sage.quadratic_forms.quadratic_form__neighbors import neighbor_iteration
E8=matrix(ZZ,[[2,-1,0,0,0,0,0,0],[-1,2,-1,0,0,0,0,0],[0,-1,2,-1,0,0,0,-1],[0,0,-1,2,-1,0,0,0],[0,0,0,-1,2,-1,0,0],[0,0,0,0,-1,2,-1,0],[0,0,0,0,0,-1,2,0],[0,0,-1,0,0,0,0,2]])
def sublattice(v):
    v=vector(ZZ,v); form=[sum(v[j]*E8[j,i] for j in range(8)) for i in range(8)]
    M=matrix(ZZ,[form+[-3]]); K=M.right_kernel().basis_matrix()
    return matrix(ZZ,8,8,[list(K.row(i)[:8]) for i in range(8)])
for v in [[1,0,1,0,0,0,0,0],[2,1,0,0,0,0,0,0],[1,1,1,0,0,0,0,0]]:
    B=sublattice(v); G=B*E8*B.transpose(); Q=QuadraticForm(ZZ,G); D=IntegralLattice(G).discriminant_group()
    print('v',v,'v2mod3',(vector(ZZ,v)*E8*vector(ZZ,v))%3,'roots',len(Q.short_vector_list_up_to_length(2)[1]),'aut',Q.automorphism_group().order(),'D',D.invariants(),'q2set',sorted(set(str(x.q()) for x in D)),'mass',Q.conway_mass())
print('--- neighbor enum cyc2 ---')
for v in [[1,0,1,0,0,0,0,0],[1,1,1,0,0,0,0,0]]:
    B=sublattice(v); G=B*E8*B.transpose(); Q=QuadraticForm(ZZ,G); mass=Q.conway_mass()
    if mass != QQ(1)/645120: continue
    D=IntegralLattice(G).discriminant_group()
    # identify q2 value of generator
    qs=[str(x.q()) for x in D]
    if '(9,)' not in str(D.invariants()): continue
    # check class a=2: q2 generator should be 4/9 or 10/9 or16/9? squares*? a=2 gives q=2k²/9 -> q2=4k²/9: values 0,4/9,16/9,10/9.
    if '4/9' not in qs: continue
    set_random_seed(20261217)
    res=neighbor_iteration([Q],2,mass=mass,algorithm='random',max_neighbors=500)
    auts=sorted(int(R.automorphism_group().order()) for R in res)
    roots=sorted(int(len(R.short_vector_list_up_to_length(2)[1])) for R in res)
    s=sum(QQ(1)/QQ(a) for a in auts)
    print('seed v',v,'mass',mass,'n',len(res),'auts',auts,'roots',roots,'sum',s,'ok',s==mass)
    for R in res: print(matrix(ZZ,R.matrix()))
