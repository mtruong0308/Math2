from sage.all import *
G=matrix(ZZ,[[2,0],[0,2]])
L=IntegralLattice(G)
D=L.discriminant_group()
print(type(D))
print([a for a in dir(D) if not a.startswith('_')])
print('card',D.cardinality())
el=list(D)
print('len',len(el), el)
x=el[1]
print(type(x), [a for a in dir(x) if not a.startswith('_')])
print('quadratic?', x.quadratic() if hasattr(x,'quadratic') else 'no')
print(hasattr(L,'discriminant_group'))
