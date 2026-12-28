from sage.all import *
G = matrix(ZZ,[[2]])
Q = QuadraticForm(ZZ,G)
print(Q.discriminant_group())
D = Q.discriminant_group()
print(type(D), dir(D)[:50])
G2 = matrix(ZZ,[[2,0],[0,2]])
Q2=QuadraticForm(ZZ,G2); D2=Q2.discriminant_group(); print(D2, D2.order(), D2.gens())
print(dir(Q)[:100])
