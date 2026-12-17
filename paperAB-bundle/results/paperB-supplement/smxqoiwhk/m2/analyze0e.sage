exec(open('structure_lib.sage').read())
import json
from collections import Counter
data=json.load(open('rank15_classes.json'))
G=matrix(ZZ,data[0]['G'])
roots,simple,C,B=root_simple_data(G)
# K basis
Mmat=G*B.transpose()
ker=Mmat.left_kernel_matrix()
K=matrix(ZZ, [[ZZ(x) for x in row] for row in ker.rows()]).saturation()
GK=K*G*K.transpose()
BK=matrix(ZZ, list(B.rows())+list(K.rows()))
print('BK det',BK.det(),'GK',GK)
# coordinates of standard L basis e_i in BK basis: e_i = row i of BK^{-1} * rows BK
BKi=BK.inverse()
# classes in A_R (first 13 coords) and A_K (last 2)
def mod1(t): return tuple(x-x.floor() for x in t)
H=[]
for i in range(15):
    row=BKi.row(i)
    cR=mod1(row[:13]); cK=mod1(row[13:])
    H.append((cR,cK))
print('raw H gens:')
for h in H: print(h)
# check H group order
def add_pair(a,b): return (add_mod1(a[0],b[0]), add_mod1(a[1],b[1]))
zero=(tuple(QQ(0) for _ in range(13)),tuple(QQ(0) for _ in range(2)))
Hset={zero}
for g in H:
    new=set(Hset)
    for a in Hset:
        for k in range(1,7):
            # add k*g
            cur=a
            for _ in range(k): cur=add_pair(cur,g)
            new.add(cur)
    Hset=new
    if len(Hset)>7: break
print('H size',len(Hset))
for h in Hset: print(' h',h, 'qR',qval(C,h[0]),'qK',(vector(QQ,list(h[1]))*GK*vector(QQ,list(h[1]))/2))
