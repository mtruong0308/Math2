from sage.all import *
import json
classes=json.load(open('work/classes.json'))
G=matrix(ZZ,classes[0]['G']); L=IntegralLattice(G)
for M in L.automorphisms().gens():
    M=matrix(ZZ,M)
    print('M G M^T==G', M*G*M.transpose()==G, ' M^T G M==G', M.transpose()*G*M==G)
