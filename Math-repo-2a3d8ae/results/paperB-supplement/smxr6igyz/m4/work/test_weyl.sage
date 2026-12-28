from sage.all import *
W = WeylGroup(['E',6], prefix='s')
print(type(W), W.domain())
print('simple refs', W.simple_reflections())
print('gens', W.gens())
R = RootSystem(['E',6]).root_lattice()
roots = list(R.roots())
print('num roots', len(roots), 'pos', len(list(R.positive_roots())))
s = W.simple_reflections()
print('s0 domain action', s[1].domain())
# try list elements for A2 first
Wa = WeylGroup(['A',2], prefix='s')
print('A2 list', list(Wa))
print('A2 gens matrices', [g.matrix() for g in Wa.gens()])
