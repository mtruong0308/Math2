from common import *
classes14=load_grams('classes14.txt')
pairs=[('D10 vs E8+A1^2', D(10), block_diagonal_matrix(E8(), matrix(ZZ,[[2,0],[0,2]]))),
       ('D14 vs E8+D6', D(14), block_diagonal_matrix(E8(),D(6))),
       ('D14 vs L4', D(14), classes14[2]),
       ('D14 vs L5', D(14), classes14[3]),
       ('L4 vs L5', classes14[2], classes14[3])]
for nm,G1,G2 in pairs:
    Q1=QuadraticForm(ZZ,G1); Q2=QuadraticForm(ZZ,G2)
    print(nm, "local_equiv:", Q1.is_locally_equivalent_to(Q2), flush=True)
    print("   genus symbols equal:", Q1.CS_genus_symbol_list()==Q2.CS_genus_symbol_list(), flush=True)
    print("   genus sym1:", Q1.CS_genus_symbol_list(), flush=True)
    print("   genus sym2:", Q2.CS_genus_symbol_list(), flush=True)
print("masses:")
for nm,G in [('A1^2',matrix(ZZ,[[2,0],[0,2]])),('D6',D(6)),('D10',D(10)),('E8+A1^2',block_diagonal_matrix(E8(),matrix(ZZ,[[2,0],[0,2]]))),('D14',D(14)),('E8+D6',block_diagonal_matrix(E8(),D(6))),('L4',classes14[2]),('L5',classes14[3])]:
    Q=QuadraticForm(ZZ,G)
    print(nm, "mass", Q.conway_mass(), "aut", Q.number_of_automorphisms(), "1/aut", QQ(1)/Q.number_of_automorphisms())
