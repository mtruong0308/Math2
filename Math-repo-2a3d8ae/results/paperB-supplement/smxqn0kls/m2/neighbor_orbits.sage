# Exhaustive p=3 Kneser-neighbor orbit computation for the genus classes.
# Usage: sage neighbor_orbits.sage <name>   with name in D10,E8A1,D14,E8D6,E7sq,L4
# Runs GAP OrbitsDomain on L/3L (via Sage's libgap) under O(L), forms all
# isotropic p=3-neighbors, and checks every neighbor against the four/five
# certified classes from certify_all.sage.
from sage.all import *
from sage.quadratic_forms.quadratic_form import QuadraticForm
from sage.rings.finite_rings.finite_field_constructor import FiniteField as GF
from sage.libs.gap.libgap import libgap
import sys, time

def Dmat(n):
    M = matrix(ZZ, n, n)
    for i in range(n): M[i, i] = 2
    for i in range(n - 3):
        M[i, i + 1] = -1; M[i + 1, i] = -1
    for j in [n - 2, n - 1]:
        M[n - 3, j] = -1; M[j, n - 3] = -1
    return M

def E8mat():
    edges = [(0,1),(0,2),(2,3),(0,4),(4,5),(5,6),(6,7)]
    M = matrix(ZZ, 8, 8)
    for i in range(8): M[i, i] = 2
    for i, j in edges: M[i, j] = -1; M[j, i] = -1
    return M

def E7mat():
    edges = [(0,1),(0,2),(2,3),(0,4),(4,5),(5,6)]
    M = matrix(ZZ, 7, 7)
    for i in range(7): M[i, i] = 2
    for i, j in edges: M[i, j] = -1; M[j, i] = -1
    return M

def A1sq_mat(): return matrix(ZZ, [[2,0],[0,2]])

def discr_group(G):
    n = G.nrows(); D, U, V = G.smith_form()
    ds = [ZZ(D[i,i]) for i in range(n)]
    gens = []; coords = []
    for i in range(n):
        if ds[i] > 1:
            gens.append(V.column(i) / ds[i]); coords.append(ds[i])
    return coords, gens, ds, U, V

def L4_gram():
    R = block_diagonal_matrix(Dmat(12), A1sq_mat())
    coords, gens, ds, U, V = discr_group(R)
    h = (0,1,1,1)
    x0 = sum((h[i]*gens[i] for i in range(len(gens))), start=vector(QQ,14,[0]*14))
    den = lcm([t.denominator() for t in x0])
    rows = [vector(ZZ,14,[den if i==j else 0 for j in range(14)]) for i in range(14)]
    rows.append(vector(ZZ,[ZZ(t*den) for t in x0]))
    H = matrix(ZZ, rows).hermite_form()
    B = matrix(ZZ,[r for r in H.rows() if any(r)]) / den
    return matrix(ZZ, B * R * B.transpose())

def orbit_reps(Q, p):
    A = Q.automorphism_group()
    gens = [g.matrix().transpose().change_ring(GF(p)) for g in A.gens()]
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
    reps = fun(gens, libgap(p))
    M = GF(p)**Q.dim()
    return [M(r.sage()) for r in reps]

names = ['D10','E8A1','D14','E8D6','E7sq','L4']
lattices = {
    'D10': Dmat(10),
    'E8A1': block_diagonal_matrix(E8mat(), A1sq_mat()),
    'D14': Dmat(14),
    'E8D6': block_diagonal_matrix(E8mat(), Dmat(6)),
    'E7sq': block_diagonal_matrix(E7mat(), E7mat()),
    'L4': L4_gram(),
}
which = sys.argv[1] if len(sys.argv) > 1 else 'D14'
G = lattices[which]; Q = QuadraticForm(ZZ, G); p = 3
t = time.time()
reps = orbit_reps(Q, p)
print(f"{which}: rank={G.nrows()} det={G.det()} number of O(L)-orbits on (F_3^n \\ 0) = {len(reps)}  time={time.time()-t:.1f}s")
iso = [r for r in reps if Q(r.lift()) % p == 0]
print(f"  isotropic (Q(v)=0 mod 3) orbits: {len(iso)}")
from collections import Counter
cnt = Counter()
for r in iso:
    v = r.lift()
    Qn = Q.find_p_neighbor_from_vec(p, v).lll()
    matches = [nm for nm, H in lattices.items()
               if Qn.dim() == H.nrows() and Qn.is_globally_equivalent_to(QuadraticForm(ZZ, H))]
    print(f"  v={v} -> {matches}")
    cnt[tuple(matches)] += 1
print(f"  summary: {dict(cnt)}")
