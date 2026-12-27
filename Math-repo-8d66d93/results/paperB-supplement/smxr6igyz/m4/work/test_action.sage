from sage.all import *
import json
classes=json.load(open('work/classes.json'))
G=matrix(ZZ,classes[0]['G']); L=IntegralLattice(G); D=L.discriminant_group()
ag = L.automorphisms()
gens = list(ag.gens())
print('ngens', len(gens))
x = D.an_element()
print('an elem', x, x.lift())
M = gens[0]
print('M', M, type(M))
u = vector(QQ, x.lift())
Mu = u * M.transpose() if False else M*u
print('Mu', Mu)
# try D(Mu)
for expr in ['D(Mu)', 'D(Mu.transpose())', 'D.element_class(D, Mu)']:
    try:
        print(expr, '->', eval(expr))
    except Exception as e:
        print(expr, 'err', type(e), e)
# check if D has lift map
print([m for m in dir(D) if 'lift' in m.lower() or 'coerce' in m.lower() or 'element' in m.lower()][:30])
