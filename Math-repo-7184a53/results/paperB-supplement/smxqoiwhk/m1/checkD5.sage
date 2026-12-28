from sage.all import *
exec(open('lib_lattice.sage').read())
for n in range(4,15):
    G=cartan_D(n); D=IntegralLattice(G).discriminant_group()
    print('D'+str(n),D.invariants())
