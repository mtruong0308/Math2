from sage.all import *
for typ in [['A',2],['A',8],['D',4],['E',6],['E',7]]:
    A = matrix(ZZ, CartanMatrix(typ)); n=A.nrows()
    gens=[]
    for i in range(n):
        M=identity_matrix(ZZ,n); M[i,i]=-1
        for j in range(n):
            if j!=i: M[i,j]=-A[i,j]
        gens.append(M)
    R=RootSystem(typ).root_lattice()
    roots=[vector(ZZ,list(r.to_vector())) for r in R.roots()]
    idx={tuple(r):i for i,r in enumerate(roots)}
    perms=[Permutation([idx[tuple(g*r)]+1 for r in roots]) for g in gens]
    G=PermutationGroup(perms)
    negp = tuple(idx[tuple(-r)] for r in roots)
    elset = set(tuple(p(i)-1 for i in range(1,len(roots)+1)) for p in G)
    print(typ,'|W|',G.order(),'-I in W?', negp in elset)
