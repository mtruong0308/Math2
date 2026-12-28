from sage.all import *
A8 = matrix(ZZ, 8, 8, lambda i,j: 2 if i==j else (-1 if abs(i-j)==1 else 0))
Q = QuadraticForm(ZZ, A8)
print("det", Q.det(), "even", Q.is_even())
print("mass", Q.conway_mass())
try:
    G = Q.automorphism_group()
    print("aut group", G, G.order() if hasattr(G,'order') else '?')
except Exception as e:
    print("aut err", type(e), e)
try:
    L = IntegralLattice(A8)
    print("L", L)
    print("aut L", L.automorphism_group())
except Exception as e:
    print("int err", type(e), e)
print("short vectors", len(Q.short_vector_list_up_to_length(4)[1]))
