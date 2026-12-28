import json, sys
from math import gcd
from collections import Counter
from rank2_lib import *

ag=json.load(open('aut_gens_D600.json'))
def get_data(f, mat_file=ag):
    a,b,c=f; G=((2*a,b),(b,2*c))
    d1,d2,U,V,qs=build_A(G); Q=aut_q(d1,d2,qs)
    key=f'{a},{b},{c}'
    Mplus=mat_file[key]['Mplus']; detmins=mat_file[key]['detminus']
    gens=[(( -1,0),(0,-1))]
    if Mplus is not None: gens.append(((Mplus[0],Mplus[1]),(Mplus[2],Mplus[3])))
    for X in detmins: gens.append(((X[0],X[1]),(X[2],X[3])))
    gensA=[action_tuple(M,G,d1,d2,U,V) for M in gens]
    img=subgroup(gensA,d1,d2)
    return d1,d2,Q,img,gens,gensA

def order(t,d1,d2):
    e=(1%d1,0,0,1%d2); cur=e; k=0
    while True:
        k+=1; cur=compose(t,cur,d1,d2)
        if cur==e: return k
def group_orders(G,d1,d2): return Counter(order(x,d1,d2) for x in G)
def is_abelian(G,d1,d2):
    L=list(G)
    for i,x in enumerate(L):
        for y in L[i+1:]:
            if compose(x,y,d1,d2)!=compose(y,x,d1,d2): return False
    return True
def center(G,d1,d2):
    return {x for x in G if all(compose(x,y,d1,d2)==compose(y,x,d1,d2) for y in G)}
def gpow(t,k,d1,d2):
    e=(1%d1,0,0,1%d2)
    while k:
        if k&1: e=compose(e,t,d1,d2)
        t=compose(t,t,d1,d2); k//=2
    return e
def derived(G,d1,d2):
    L=list(G); coms=set()
    for x in L:
        for y in L:
            xi=gpow(x,order(x,d1,d2)-1,d1,d2); yi=gpow(y,order(y,d1,d2)-1,d1,d2)
            coms.add(compose(compose(x,y,d1,d2),compose(xi,yi,d1,d2),d1,d2))
    return subgroup(list(coms),d1,d2)

if __name__=='__main__':
    for s in sys.argv[1:]:
        f=tuple(map(int,s.split(',')))
        d1,d2,Q,img,gens,gensA=get_data(f)
        print('form',f,'A',d1,d2,'|Q|',len(Q),'|img|',len(img),'surj',len(Q)==len(img))
        print('  Q orders',dict(group_orders(Q,d1,d2)),'abelian',is_abelian(Q,d1,d2),'|center|',len(center(Q,d1,d2)),'|derived|',len(derived(Q,d1,d2)))
        print('  img orders',dict(group_orders(img,d1,d2)))
        print('  gens orders',[order(t,d1,d2) for t in gensA], 'detminus',ag[f'{f[0]},{f[1]},{f[2]}']['detminus'])
