exec(open('structure_lib.sage').read())
import json
data=json.load(open('rank15_classes.json'))
G=matrix(ZZ,data[0]['G'])
roots,simple,C,B=root_simple_data(G)
Mmat=G*B.transpose(); ker=Mmat.left_kernel_matrix()
K=matrix(ZZ, [[ZZ(x) for x in row] for row in ker.rows()]).saturation()
BK=matrix(ZZ, list(B.rows())+list(K.rows()))
MK=matrix(ZZ,[[1,1],[0,-1]])
D=block_diagonal_matrix(identity_matrix(ZZ,13),MK)
M=BK.inverse()*D*BK
print('M integral',all(x in ZZ for x in M.list()))
Mz=matrix(ZZ,M)
print('M G M^T=G',Mz*G*Mz.transpose()==G,'M^2=I',Mz*Mz==identity_matrix(ZZ,15),'det',Mz.det())
L=IntegralLattice(G); DD=L.discriminant_group(); el=list(DD)
lifts=[vector(QQ,list(x.lift())) for x in el]
def frac_key(v): return tuple((v[i]-v[i].floor()) for i in range(len(v)))
keys={frac_key(v):i for i,v in enumerate(lifts)}
perm=[]
for v in lifts:
    w=Mz.transpose()*v
    perm.append(keys[frac_key(w)])
print('perm',perm,'nontriv',perm!=list(range(8)))
print('M=',Mz)
