exec(open('structure_lib.sage').read())
import json
from collections import Counter
data=json.load(open('rank15_classes.json'))
G=matrix(ZZ,data[6]['G'])
roots,simple,C,B=root_simple_data(G)
print('C',C)
A=discr_elements(C)
print('A size',len(A))
print('q counter',Counter(qval(C,x) for x in A))
print('sample',A[:5],[qval(C,x) for x in A[:5]])
# compare with Sage's own q
L=IntegralLattice(C); D=L.discriminant_group()
print('sage q counter',Counter(x.q() for x in D))
# check H
Binv=B.inverse()
gens=[vec_mod1(vector(QQ,list(Binv.row(i)))) for i in range(15)]
print('gens',gens)
H=subgroup(gens,C); print('H',H)
reps=A
print('reps q',Counter(qval(C,x) for x in reps))
