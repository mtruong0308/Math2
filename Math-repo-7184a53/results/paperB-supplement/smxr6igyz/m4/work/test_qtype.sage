from sage.all import *
G=matrix(ZZ,[[2,-1,0,0,0,0,0,0],[-1,2,-1,0,0,0,0,0],[0,-1,2,-1,0,0,0,-1],[0,0,-1,2,-1,0,0,0],[0,0,0,-1,2,-1,0,0],[0,0,0,0,-1,2,-1,0],[0,0,0,0,0,-1,2,0],[0,0,-1,0,0,0,0,2]])
D=IntegralLattice(G).discriminant_group()
x=list(D)[1]
print(type(x.q()), x.q(), repr(x.q()))
print([m for m in dir(x.q()) if 'lift' in m or 'rational' in m or 'numerator' in m][:20])
