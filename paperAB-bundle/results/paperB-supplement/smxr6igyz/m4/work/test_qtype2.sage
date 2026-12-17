from sage.all import *
import json
classes=json.load(open('work/classes.json'))
G=matrix(ZZ,classes[0]['G']); D=IntegralLattice(G).discriminant_group()
x=list(D)[1]
q=x.q()
print(type(q), q, repr(q))
print([m for m in dir(q) if not m.startswith('_')][:50])
E8=matrix(ZZ,[[2,-1,0,0,0,0,0,0],[-1,2,-1,0,0,0,0,0],[0,-1,2,-1,0,0,0,-1],[0,0,-1,2,-1,0,0,0],[0,0,0,-1,2,-1,0,0],[0,0,0,0,-1,2,-1,0],[0,0,0,0,0,-1,2,0],[0,0,-1,0,0,0,0,2]])
v=vector(ZZ,[1,0,0,0,0,0,0,0]); form=[sum(v[j]*E8[j,i] for j in range(8)) for i in range(8)]
M=matrix(ZZ,[form+[-3]]); K=M.right_kernel().basis_matrix(); B=matrix(ZZ,8,8,[list(K.row(i)[:8]) for i in range(8)])
G2=B*E8*B.transpose(); D2=IntegralLattice(G2).discriminant_group()
print('G2 det',G2.det(),'D2',D2.invariants(),'nel',len(list(D2)))
y=list(D2)[1]; print('y.q', y.q(), type(y.q()))
