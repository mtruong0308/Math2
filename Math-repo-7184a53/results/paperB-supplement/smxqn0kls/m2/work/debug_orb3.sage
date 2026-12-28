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
gens=[g.matrix().transpose().change_ring(GF(3)) for g in A.gens()]
fun = libgap.function_factory("""function(gens, p)
    local one, G, V, n, orbs;
    one:= One(GF(p));
    G:=Group(List(gens, g -> g*one));
    n:= Size(gens[1]);
    V:= GF(p)^n;
    orbs:= OrbitsDomain(G, V, OnLines);
    return List(orbs, o -> Length(o));
    end;""")
sizes=fun(gens, libgap(3))
print(libgap.Length(sizes))
from collections import Counter
print(Counter(sizes.sage()))
