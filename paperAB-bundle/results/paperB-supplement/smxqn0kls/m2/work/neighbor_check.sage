from common import *
from sage.rings.finite_rings.finite_field_constructor import FiniteField as GF
from sage.libs.gap.libgap import libgap
import time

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

classes14=load_grams('classes14.txt')
lattices = {
 'R10_D10': D(10),
 'R10_E8+A1^2': block_diagonal_matrix(E8(), matrix(ZZ,[[2,0],[0,2]])),
 'R14_D14': D(14),
 'R14_E8+D6': block_diagonal_matrix(E8(), D(6)),
 'R14_L4': classes14[2],
 'R14_L5': classes14[3],
}
# for rank 10 do exhaustive p=3 neighbors from D10
p=3
for seedname in ['R10_D10']:
    G=lattices[seedname]; Q=QuadraticForm(ZZ,G)
    reps=orbit_reps(Q,p)
    iso=[r for r in reps if Q(r.lift())%p==0]
    print(seedname, "orbits", len(reps), "isotropic orbits", len(iso), flush=True)
    for r in iso:
        v=r.lift()
        Qn=Q.find_p_neighbor_from_vec(p,v).lll()
        matches=[nm for nm,H in lattices.items() if nm.startswith('R10') and Qn.is_globally_equivalent_to(QuadraticForm(ZZ,H))]
        print("  neighbor from",v,"->",matches, flush=True)
