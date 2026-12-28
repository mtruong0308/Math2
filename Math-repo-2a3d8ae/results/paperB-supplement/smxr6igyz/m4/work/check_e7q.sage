from sage.all import *
G=matrix(ZZ,[[2,0,-1,0,0,0,0],[0,2,0,-1,0,0,0],[-1,0,2,-1,0,0,0],[0,-1,-1,2,-1,0,0],[0,0,0,-1,2,-1,0],[0,0,0,0,-1,2,-1],[0,0,0,0,0,-1,2]])
v=vector(QQ,[0,-1/2,0,0,-1/2,0,1/2])
print(v*G*v, QQ(v*G*v)/2)
L=IntegralLattice(G); D=L.discriminant_group()
x=list(D)[1]
print('x.q', x.q(), 'lift', x.lift(), 'squared/2', QQ(vector(QQ,x.lift())*G*vector(QQ,x.lift()))/2)
