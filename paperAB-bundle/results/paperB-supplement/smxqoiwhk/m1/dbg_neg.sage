from sage.all import *
from collections import Counter
exec(open('lib_lattice.sage').read())
G7=block_diagonal_matrix([cartan_A(1),cartan_D(6)])
print('G7',G7[0,0])
print('-G7',(-G7)[0,0])
print('qdist -G7 direct', Counter(qval_key(k,-G7) for k in disc_keys(IntegralLattice(-G7))[1]))
print('qdist G7 direct', Counter(qval_key(k,G7) for k in disc_keys(IntegralLattice(G7))[1]))
