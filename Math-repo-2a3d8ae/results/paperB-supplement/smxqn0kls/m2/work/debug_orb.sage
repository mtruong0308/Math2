from sage.quadratic_forms.quadratic_form import QuadraticForm
from sage.matrix.constructor import matrix
from sage.rings.finite_rings.finite_field_constructor import FiniteField as GF
from sage.libs.gap.libgap import libgap
def D(n):
    M=matrix(ZZ,n,n)
    for i in range(n): M[i,i]=2
    for i in range(n-3):
        M[i,i+1]=-1; M[i+1,i]=-1
    for j in [n-2,n-1]:
        M[n-3,j]=-1; M[j,n-3]=-1
    return M
Q=QuadraticForm(ZZ,D(6))
A=Q.automorphism_group()
print(type(A), A.order(), len(A.gens()))
for g in A.gens()[:3]:
    print(g.matrix())
gens=[g.matrix().transpose().change_ring(GF(3)) for g in A.gens()]
print(gens[:2])
one=libgap.One(libgap.GF(3))
print("one", one)
g0=libgap(gens[0])
print("g0", g0)
# test orbit of vector
v=libgap([1,0,0,0,0,0])
print("v*g0", v*g0)
G=libgap.Group([libgap(g) for g in gens[:5]])
print("G size", libgap.Size(G))
