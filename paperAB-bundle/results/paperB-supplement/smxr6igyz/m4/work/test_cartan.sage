from sage.all import *
C = CartanMatrix(['E',6])
print(C)
A = matrix(ZZ, C)
print('A=',A)
# convention: A[i,j] = 2(ai,aj)/(ai,ai)? check E6 determined
# build reflection matrices correctly using A[i,j] or A[j,i]
for conv in [0,1]:
    gens=[]
    for i in range(6):
        M = identity_matrix(ZZ,6)
        for j in range(6):
            c = A[i,j] if conv==0 else A[j,i]
            M[i,j] = -c if j!=i else 1
        gens.append(M)
    # order of each
    print('conv',conv,'dets',[g.det() for g in gens], 'squares',[g*g for g in gens])
    try:
        G = MatrixGroup(gens)
        # check braid relation / orders via Coxeter matrix
        print('orders of products', [ (g*h).order() if (g*h).is_finite() else 'inf' for g in gens for h in gens][:10])
    except Exception as e: print('err',e)
# Use WeylGroup matrices on simple roots
W = WeylGroup(['E',6], prefix='s')
print('W gens matrices')
for s in W.simple_reflections():
    print(s.matrix())
