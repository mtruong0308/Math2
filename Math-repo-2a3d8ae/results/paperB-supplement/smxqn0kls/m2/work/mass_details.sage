from common import *
classes14=load_grams('classes14.txt')
forms=[('A1^2 rank2',matrix(ZZ,[[2,0],[0,2]])),
       ('D6 rank6',D(6)),
       ('D10 rank10',D(10)),
       ('E8+A1^2 rank10',block_diagonal_matrix(E8(), matrix(ZZ,[[2,0],[0,2]]))),
       ('D14 rank14',D(14)),
       ('E8+D6 rank14',block_diagonal_matrix(E8(),D(6))),
       ('L4 rank14',classes14[2]),
       ('L5 rank14',classes14[3])]
for nm,G in forms:
    Q=QuadraticForm(ZZ,G)
    # doubled form as in conway_mass
    Q2=Q.scale_by_factor(2)
    print(nm)
    print("  det",Q.det(),"genus symbol",Q.CS_genus_symbol_list())
    print("  conway_mass",Q.conway_mass())
    print("  standard_mass",Q2.conway_standard_mass())
    for p in [2]:
        print("  p=",p,"conway_p_mass",Q2.conway_p_mass(p),"standard_p_mass",Q2.conway_standard_p_mass(p),"ratio",Q2.conway_p_mass(p)/Q2.conway_standard_p_mass(p))
