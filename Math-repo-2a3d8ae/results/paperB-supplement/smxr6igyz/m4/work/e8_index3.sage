from sage.all import *
E8=matrix(ZZ,[[2,-1,0,0,0,0,0,0],[-1,2,-1,0,0,0,0,0],[0,-1,2,-1,0,0,0,-1],[0,0,-1,2,-1,0,0,0],[0,0,0,-1,2,-1,0,0],[0,0,0,0,-1,2,-1,0],[0,0,0,0,0,-1,2,0],[0,0,-1,0,0,0,0,2]])
def sublattice(v):
    v=vector(ZZ,v)
    form=[sum(v[j]*E8[j,i] for j in range(8)) for i in range(8)]
    M=matrix(ZZ,[form+[-3]])
    K=M.right_kernel().basis_matrix()
    B=matrix(ZZ,8,8,[list(K.row(i)[:8]) for i in range(8)])
    return B
cands=[[1,0,0,0,0,0,0,0],[1,1,1,1,1,1,1,1],[2,1,0,0,0,0,0,0],[1,2,3,4,5,6,1,2],[1,1,1,0,0,0,0,0],[1,0,1,0,1,0,1,0],[2,2,1,1,0,0,0,0]]
for v in cands:
    B=sublattice(v)
    G=B*E8*B.transpose()
    Q=QuadraticForm(ZZ,G)
    L=IntegralLattice(G); D=L.discriminant_group()
    qs=sorted(set(str(x.q()) for x in D))
    try: aut=Q.automorphism_group().order()
    except Exception as e: aut='err'
    print('v',v,'v2mod3',(vector(ZZ,v)*E8*vector(ZZ,v))%3,'det',G.det(),'roots',len(Q.short_vector_list_up_to_length(2)[1]),'aut',aut,'D',D.invariants(),'q2set',qs,'mass',Q.conway_mass())
