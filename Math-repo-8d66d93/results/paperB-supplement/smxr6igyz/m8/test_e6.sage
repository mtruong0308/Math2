from sage.all import *
R = RootSystem(['E',6])
L = R.root_lattice()
print('basis', L.basis())
print('simple roots', [L.simple_root(i) for i in range(1,7)])
print('cartan', L.cartan_matrix())
# try automorphism group of cartan matrix graph via root lattice
print([m for m in dir(L) if 'auto' in m.lower() or 'iso' in m.lower()])
print([m for m in dir(R) if 'auto' in m.lower()])
# root lattice ambient?
print('ambient', L.ambient())
