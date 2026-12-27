import sys
from rank2_lib import *
from math import gcd
from collections import Counter

def form_data(f):
    a,b,c=f
    G=((2*a,b),(b,2*c))
    lam=abs(gcd(gcd(abs(G[0][0]),abs(G[0][1])),gcd(abs(G[1][0]),abs(G[1][1]))))
    H=((G[0][0]//lam,G[0][1]//lam),(G[1][0]//lam,G[1][1]//lam))
    d1,d2,U,V,qs=build_A(G)
    Q=aut_q(d1,d2,qs)
    gensH=gens_O(H)
    gensA=[action_tuple(M,G,d1,d2,U,V) for M in gensH]
    img=subgroup(gensA,d1,d2)
    return d1,d2,Q,img,gensH,gensA

def gmul(t1,t2,d1,d2): return compose(t1,t2,d1,d2)
def gpow(t,k,d1,d2):
    e=(1%d1,0,0,1%d2)
    while k:
        if k&1: e=compose(e,t,d1,d2)
        t=compose(t,t,d1,d2); k//=2
    return e
def order(t,d1,d2):
    e=(1%d1,0,0,1%d2); cur=e; k=0
    while True:
        k+=1; cur=compose(t,cur,d1,d2)
        if cur==e: return k
def group_orders(G,d1,d2):
    return Counter(order(x,d1,d2) for x in G)
def is_abelian(G,d1,d2):
    L=list(G)
    for i,x in enumerate(L):
        for y in L[i+1:]:
            if compose(x,y,d1,d2)!=compose(y,x,d1,d2): return False
    return True
def center(G,d1,d2):
    return {x for x in G if all(compose(x,y,d1,d2)==compose(y,x,d1,d2) for y in G)}
def derived(G,d1,d2):
    coms=set()
    L=list(G)
    for x in L:
        for y in L:
            # x y x^-1 y^-1 ; inverse compute by power order-1
            xi=gpow(x,order(x,d1,d2)-1,d1,d2); yi=gpow(y,order(y,d1,d2)-1,d1,d2)
            coms.add(compose(compose(x,y,d1,d2),compose(xi,yi,d1,d2),d1,d2))
    return subgroup(list(coms),d1,d2)

if __name__=='__main__':
    for f in [tuple(map(int,s.split(','))) for s in sys.argv[1:]]:
        d1,d2,Q,img,gensH,gensA=form_data(f)
        print('form',f,'A',d1,d2,'|Q|',len(Q),'|img|',len(img))
        print('  Q orders',group_orders(Q,d1,d2),'abelian',is_abelian(Q,d1,d2),'center',len(center(Q,d1,d2)),'derived',len(derived(Q,d1,d2)))
        print('  img orders',group_orders(img,d1,d2),'abelian',is_abelian(img,d1,d2),'normal?', all(compose(compose(g,i,d1,d2),gpow(g,order(g,d1,d2)-1,d1,d2),d1,d2) in img for g in Q for i in img))
        print('  gensA',gensA,'orders',[order(t,d1,d2) for t in gensA])
