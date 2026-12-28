from sage.all import *
C=RootSystem(['D',8]).cartan_matrix()
L=IntegralLattice(C); D=L.discriminant_group()
print(type(D), D)
el=list(D)
print('len',len(el), 'inv',D.invariants())
for x in el:
    print(x, x.lift(), x.q(), D(x).q())
print('add?', el[1]+el[2], (el[1]+el[2]).q())
print('int mul', 2*el[1])
print('zero', el[0], 'order', el[1].order())
# check q values for A2
C2=RootSystem(['A',2]).cartan_matrix(); D2=IntegralLattice(C2).discriminant_group()
print('A2', [(x.lift(), x.q()) for x in D2])
