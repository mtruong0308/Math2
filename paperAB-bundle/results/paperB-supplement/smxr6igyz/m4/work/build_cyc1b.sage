from sage.all import *
import json
E7=matrix(ZZ,[[2,0,-1,0,0,0,0],[0,2,0,-1,0,0,0],[-1,0,2,-1,0,0,0],[0,-1,-1,2,-1,0,0],[0,0,0,-1,2,-1,0],[0,0,0,0,-1,2,-1],[0,0,0,0,0,-1,2]])
g=vector(QQ,[0,-1/2,0,0,-1/2,0,1/2])
ip = E7*g
print('ip', ip)
G=matrix(QQ,8,8,0)
G[:7,:7]=E7
for i in range(7):
    G[i,7]=ip[i]; G[7,i]=ip[i]
G[7,7]=6
print('G', G, 'det', G.det(), 'integral', all(x.denominator()==1 for x in G.list()))
GZ=matrix(ZZ,G)
Q=QuadraticForm(ZZ,GZ)
print('det',Q.det(),'even',Q.is_even(),'roots',len(Q.short_vector_list_up_to_length(2)[1]),'aut',Q.automorphism_group().order(),'mass',Q.conway_mass())
classes=json.load(open('work/classes.json'))
Gcyc1=matrix(ZZ,classes[1]['G'])
Q1=QuadraticForm(ZZ,Gcyc1)
print('equiv to cyc1?', Q.is_globally_equivalent_to(Q1))
print('GZ', GZ)
