from sage.all import *
import json
classes=json.load(open('work/classes.json'))
G=matrix(ZZ,classes[0]['G']); L=IntegralLattice(G); D=L.discriminant_group()
for attr in ['cover','V','W','gens','invariants','gram_matrix_quadratic','gram_matrix_bilinear','dual_lattice']:
    try: print(attr, getattr(D,attr)() if callable(getattr(D,attr)) else getattr(D,attr))
    except Exception as e: print(attr,'err',e)
print('Bdual', L.dual_lattice().basis_matrix())
print('Ginv', G.inverse())
print('D gens lifts', [(g, g.lift()) for g in D.gens()])
print('D gens coords?', [g for g in D.gens()])
# check lift of gens equals rows of dual basis?
Bd = L.dual_lattice().basis_matrix()
for g in D.gens():
    print('g',g,'lift',g.lift(), 'row?', any(vector(QQ,g.lift())==Bd.row(i) for i in range(8)))
print('D element constructor?', D._element_constructor_)
try:
    print('D(vector)', D(vector(QQ, Bd.row(0))))
except Exception as e: print('D(vec) err', type(e), e)
try:
    print('D(Bd.row(0))', D(Bd.row(0)))
except Exception as e: print('D(row) err', type(e), e)
