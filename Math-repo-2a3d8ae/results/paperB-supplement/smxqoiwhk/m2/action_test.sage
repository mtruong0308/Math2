from sage.all import *
import json
data=json.load(open('rank15_classes.json'))
G=matrix(ZZ,data[6]['G'])
L=IntegralLattice(G)
D=L.discriminant_group()
print('D gens',D.gens(),'card',D.cardinality())
el=list(D)
print('elements',el)
for x in el:
    print(x, 'q',x.q(),'lift',x.lift(), type(x.lift()))
A=L.orthogonal_group()
print('order',A.order(),'ngens',len(A.gens()))
for i,g in enumerate(A.gens()):
    M=g.matrix() if hasattr(g,'matrix') else g
    print('gen',i, M)
    # test action on lift
    x=el[1]
    v=x.lift()
    print(' v',v,'v*M',v*M if v.parent().is_ambient() else '?')
    break
