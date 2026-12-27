exec(open('structure_lib.sage').read())
import json
from collections import Counter
data=json.load(open('rank15_classes.json'))
G=matrix(ZZ,data[0]['G'])
roots,simple,C,B=root_simple_data(G)
Mmat=G*B.transpose(); ker=Mmat.left_kernel_matrix()
K=matrix(ZZ, [[ZZ(x) for x in row] for row in ker.rows()]).saturation()
GK=K*G*K.transpose()
BK=matrix(ZZ, list(B.rows())+list(K.rows())); BKi=BK.inverse()
def mod1(t): return tuple(x-x.floor() for x in t)
AR=discr_elements(C)
LK=IntegralLattice(GK); AK=LK.discriminant_group()
AKel=[mod1(vector(QQ,list(x.lift()))) for x in AK]
# H
def addpair(a,b): return (add_mod1(a[0],b[0]), add_mod1(a[1],b[1]))
zero=(tuple(QQ(0) for _ in range(13)),tuple(QQ(0) for _ in range(2)))
def genmul(g,k):
    r=zero
    for _ in range(k): r=addpair(r,g)
    return r
HP={zero}
for i in range(15):
    row=BKi.row(i); g=(mod1(row[:13]),mod1(row[13:]))
    for k in range(1,7): HP.add(genmul(g,k))
# Out(A13): reversal permutation i -> 12-i on simple basis (0-index)
perms=graph_automorphisms(C)
print('graph aut order',len(perms))
p=[q for q in perms if q!=tuple(range(13))][0]
P=perm_to_matrix(p)
print('P action on AR?', all(mod1(vector(QQ,list(x))*P) in AR for x in AR))
# O(K) elements
Gp=IntegralLattice(GK).orthogonal_group(); gensK=[matrix(QQ,g.matrix()) for g in Gp.gens()]
OKels=[identity_matrix(QQ,2), -identity_matrix(QQ,2), gensK[1], -gensK[1]]
print('OKels', [m.list() for m in OKels])
def actR(x,P): return mod1(vector(QQ,list(x))*P)
def actK(x,M): return mod1(vector(QQ,list(x))*M)
S=[]
for Pr in [identity_matrix(ZZ,13), P]:
    for M in OKels:
        good=True
        for h in HP:
            y=(actR(h[0],Pr),actK(h[1],M))
            if y not in HP: good=False; break
        if good:
            S.append((Pr,M))
print('S order',len(S))
for Pr,M in S:
    print(' P is I?',Pr==identity_matrix(ZZ,13),'M',M.list())
# action on A_L
All=[(a,k) for a in AR for k in AKel]
Hperp=[x for x in All if all((vector(QQ,list(x[0]))*C*vector(QQ,list(h[0])) + vector(QQ,list(x[1]))*GK*vector(QQ,list(h[1]))) in ZZ for h in HP)]
reps=[]; used=set()
for x in Hperp:
    if x in used: continue
    reps.append(x)
    for h in HP: used.add(addpair(x,h))
def qpair(p): return qval(C,p[0]) + (vector(QQ,list(p[1]))*GK*vector(QQ,list(p[1]))/2)
print('q reps',Counter((lambda q:q-q.floor())(qpair(x)) for x in reps))
for Pr,M in S:
    perm=[]
    for x in reps:
        y=(actR(x[0],Pr),actK(x[1],M))
        idx=[i for i,rep in enumerate(reps) if addpair(y,(neg_mod1(rep[0]),neg_mod1(rep[1]))) in HP][0]
        perm.append(idx)
    print('elem I?',Pr==identity_matrix(ZZ,13),'M',M.list(),'perm',perm,'nontriv',perm!=list(range(8)))
