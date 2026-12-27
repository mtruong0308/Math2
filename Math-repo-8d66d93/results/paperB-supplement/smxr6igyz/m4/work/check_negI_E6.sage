from sage.all import *
A=matrix(ZZ,CartanMatrix(['E',6])); n=6
gens=[]
for i in range(n):
    M=identity_matrix(ZZ,n); M[i,i]=-1
    for j in range(n):
        if j!=i: M[i,j]=-A[i,j]
    gens.append(M)
R=RootSystem(['E',6]).root_lattice()
roots=[vector(ZZ,list(r.to_vector())) for r in R.roots()]
idx={tuple(r):i for i,r in enumerate(roots)}
perms=[Permutation([idx[tuple(g*r)]+1 for r in roots]) for g in gens]
G=PermutationGroup(perms)
negp=tuple(idx[tuple(-r)] for r in roots)
elset=set(tuple(p(i)-1 for i in range(1,73)) for p in G)
print('E6 |W|=',G.order(),' -I in W(E6)? ', negp in elset)
