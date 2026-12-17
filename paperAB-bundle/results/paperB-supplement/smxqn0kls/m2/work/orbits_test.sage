from sage.quadratic_forms.quadratic_form import QuadraticForm
from sage.matrix.constructor import matrix
from sage.rings.finite_rings.finite_field_constructor import FiniteField as GF
from sage.libs.gap.libgap import libgap
import time
def D(n):
    M=matrix(ZZ,n,n)
    for i in range(n): M[i,i]=2
    for i in range(n-3):
        M[i,i+1]=-1; M[i+1,i]=-1
    for j in [n-2,n-1]:
        M[n-3,j]=-1; M[j,n-3]=-1
    return M

def orbit_reps(Q,p):
    A=Q.automorphism_group()
    gens=[g.matrix().transpose().change_ring(GF(p)) for g in A.gens()]
    fun = libgap.function_factory("""function(gens, p)
        local one, G, V, n, orbs, reps, o, x;
        one:= One(GF(p));
        G:=Group(List(gens, g -> g*one));
        n:= Size(gens[1]);
        V:= GF(p)^n;
        orbs:= OrbitsDomain(G, V, OnPoints);
        reps:=[];
        for o in orbs do
            for x in o do
                if not IsZero(x) then Add(reps, x); break; fi;
            od;
        od;
        return reps;
        end;""")
    reps=fun(gens, libgap(p))
    M=GF(p)**Q.dim()
    return [M(r.sage()) for r in reps]

for n in [14]:
    Q=QuadraticForm(ZZ,D(n))
    t=time.time(); reps=orbit_reps(Q,3); print("n",n,"orbits",len(reps),"time",time.time()-t)
    iso=[r for r in reps if Q(r.lift())%3==0]
    print("  isotropic orbits",len(iso))
    for r in iso[:10]:
        print("   ", r.lift(), Q(r.lift()))
