from rank2_lib import *
from rank2_aut import gens_for_form, det2
from collections import Counter

def order(t,d1,d2):
    e=(1%d1,0,0,1%d2); cur=e; k=0
    while True:
        k+=1; cur=compose(t,cur,d1,d2)
        if cur==e: return k

for name,f in [('D32_Q8',(-2,4,2)),('D136_V4',(-6,4,5)),('D105_V4rank3?',(2,7,-7))]:
    a,b,c=f; G=((2*a,b),(b,2*c)); D=b*b-4*a*c
    d1,d2,U,V,qs=build_A(G); Q=aut_q(d1,d2,qs)
    mats=gens_for_form(f)
    gensA=[action_tuple(M,G,d1,d2,U,V) for M in mats]
    img=subgroup(gensA,d1,d2)
    print('===',name,'f',f,'G',G,'det',det2(G),'D',D)
    print('  SNF A=',d1,d2,'|Q|=',len(Q),'|img|=',len(img),'surj',len(Q)==len(img))
    print('  Q orders',Counter(order(t,d1,d2) for t in Q))
    print('  generators:')
    for M,t in zip(mats,gensA):
        print('   M=',M,'det',det2(M),'action',t,'ord',order(t,d1,d2),'M^T G M=G',mmul(transpose(M),mmul(G,M))==G)
    print('  images:',sorted(img))
