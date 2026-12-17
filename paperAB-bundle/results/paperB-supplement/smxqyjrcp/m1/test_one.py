from analyze_lib import *
import lib17 as L
from sage.all import *
# test on A1+D6+D8 type from rank15 style or m=2 rank23: pick A1+D4+D10+E8? Use det32 type with fullH
comps=('A1','D4','D10','E8')
G=block_diagonal_matrix([L.cartan(c) for c in comps])
Q=L.QuadModule(G)
Hlist=full_H_list(G,Q,2)
print("fullH",len(Hlist))
perms=L.out_generators(comps)
grp=L.generate_group(perms,G.nrows(),limit=100000)
print("|Out|",len(grp))
for H in Hlist[:2]:
    B,GL=build_L_gram(G,Q,H)
    print("GL det",GL.det(),"diag",[GL[i,i] for i in range(23)])
    print("roots L",len(QuadraticForm(ZZ,GL).short_vector_list_up_to_length(2)[1]))
    for pidx,p in enumerate(grp):
        if {Q.perm_on_module(p)[h] for h in H}==set(H):
            M=section_from_perm(G,Q,H,B,p)
            sig,_=action_on_AL(Q,H,p)
            print("stab elem order",L.perm_order(p),"sigma nontriv",is_nontrivial_sigma(sig),"M2",M*M==identity_matrix(23))
            break
