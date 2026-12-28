from sage.all import *
exec(open('lib_lattice.sage').read())
comps=['A1','D6','D8']; G=gram_of(comps); R=IntegralLattice(G)
h=tuple(QQ(x)/2 for x in [1,1,0,1,0,0,1,1,0,1,0,1,0,1,0])
L=R.overlattice([vector(QQ,h)])
print('basis matrix rows:')
B=L.basis_matrix()
print(B)
print('det basis',B.det())
print('check B*G*B^T == GL', B*G*B.transpose()==L.gram_matrix())
# basis in terms of R simple roots? R basis identity; B rows are standard coords
print('B rows integers?', all(x.denominator()==1 for x in B.list()))
print('B Gram via G:', B*G*B.transpose())
