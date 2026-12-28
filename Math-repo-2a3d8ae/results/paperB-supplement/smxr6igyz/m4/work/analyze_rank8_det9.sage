from sage.all import *
from itertools import product
import json, time

# ---------- Cartan matrices ----------
def cartan_A(n):
    M = matrix(ZZ, n, n, 0)
    for i in range(n): M[i,i] = 2
    for i in range(n-1): M[i,i+1] = M[i+1,i] = -1
    return M
def cartan_E(n):
    if n == 6:
        G = [[2,0,-1,0,0,0],[0,2,0,-1,0,0],[-1,0,2,-1,0,0],[0,-1,-1,2,-1,0],[0,0,0,-1,2,-1],[0,0,0,0,-1,2]]
    if n == 7:
        G = [[2,0,-1,0,0,0,0],[0,2,0,-1,0,0,0],[-1,0,2,-1,0,0,0],[0,-1,-1,2,-1,0,0],[0,0,0,-1,2,-1,0],[0,0,0,0,-1,2,-1],[0,0,0,0,0,-1,2]]
    return matrix(ZZ,G)

# ---------- 1. Finite quadratic modules of order 9: exact Gauss/Brown ----------
print("=== Part 1: finite quadratic modules of order 9 ===")
# use explicit CyclotomicField(9) for order 9 sums and identify +-3
C9 = CyclotomicField(9); z = C9.gen()
def gauss_cyclic(a):
    return sum(z**(a*k*k) for k in range(9))
print("cyclic q_a(x)=a x^2/9:")
rows=[]
for a in [1,2,4,5,7,8]:
    G = gauss_cyclic(a)
    # exact identify G = 3 or -3
    beta = 0 if G==3 else (4 if G==-3 else None)
    # Aut order: units u with u^2 = 1 mod 9
    aut = [u for u in range(1,9) if gcd(u,9)==1 and (u*u-1)%9==0]
    sq = (a in [1,4,7])
    print(f"  a={a}: G={G}, beta={beta}, |Aut|={len(aut)}, class={'1,4,7' if sq else '2,5,8'}")
    assert G in (3,-3)
    rows.append((a,G,beta,len(aut)))

# C3^2 forms: symmetric matrices A over F3, q(x)= x^T A x /3 mod 1
print("C3^2 forms q_A(x)=x^T A x/3 (symmetric A mod 3):")
F3 = GF(3)
forms = {}
for a,b,c in product(range(3), repeat=3):
    A = matrix(F3, [[a,b],[b,c]])
    if A.det()==0: continue
    # q values over all x in F3^2
    qvals=[]
    for x1 in range(3):
        for x2 in range(3):
            v=vector(F3,[x1,x2]); val=(v*A*v)/3
            # lift mod3 representative 0,1,2 -> Fraction /3
            num=int(val)
            qvals.append((x1,x2,Fraction(num,3)))
    key=tuple(sorted(set(qv for _,_,qv in qvals)))
    forms.setdefault(key,[]).append((a,b,c))
print("  distinct value-sets:", {str(k):len(v) for k,v in forms.items()})
# Representatives: hyperbolic xy/3 (A=[[0,?],[?,0]] with 1/2? Wait q(x)=xy/3 = x^T A x/3 needs 2A12=1 -> A12=2 mod3)
H = matrix(F3,[[0,2],[2,0]])
An = matrix(F3,[[1,0],[0,1]])
for name,A in [('hyperbolic',H),('anisotropic',An)]:
    qvals=[]
    for x1 in range(3):
        for x2 in range(3):
            v=vector(F3,[x1,x2]); num=int((v*A*v)*inverse_mod(3,3) if False else v*A*v)
            # v*A*v in F3; represent 0,1,2 -> num/3
            qvals.append(Fraction(num,3))
    G = sum(z**(3*int(Fraction(q*3))) for q in qvals)
    beta = 0 if G==3 else (4 if G==-3 else None)
    # Aut order brute force GL2(F3) preserving q
    aut=0
    for a,b,c,d in product(range(3), repeat=4):
        M=matrix(F3,[[a,b],[c,d]])
        if M.det()==0: continue
        ok=True
        for x1 in range(3):
            for x2 in range(3):
                v=vector(F3,[x1,x2]); w=M*v
                if (w*A*w) != (v*A*v): ok=False; break
            if not ok: break
        if ok: aut+=1
    print(f"  {name}: G={G}, beta={beta}, |Aut|={aut}")
    assert G in (3,-3)

# ---------- 2. Lattices and neighbor enumeration ----------
print("\n=== Part 2: rank 8 determinant 9 positive definite even lattices ===")
A8 = cartan_A(8)
E6A2 = block_diagonal_matrix([cartan_E(6), cartan_A(2)])
# explicit E7-glue class:
E7 = cartan_E(7)
gvec = vector(QQ,[0,-1/2,0,0,-1/2,0,1/2])
ip = E7*gvec
Gc1 = matrix(QQ,8,8,0); Gc1[:7,:7]=E7
for i in range(7): Gc1[i,7]=ip[i]; Gc1[7,i]=ip[i]
Gc1[7,7]=6
Gc1 = matrix(ZZ,Gc1)
print("explicit E7-glue Gram matrix:\n", Gc1)

from sage.quadratic_forms.quadratic_form__neighbors import neighbor_iteration
all_res = {}
for name, seed in [('cyclic', A8), ('hyperbolic', E6A2)]:
    Qseed = QuadraticForm(ZZ, seed)
    mass = Qseed.conway_mass()
    print(f"seed {name}: mass={mass}, |O(seed)|={Qseed.automorphism_group().order()}")
    set_random_seed(20261217)
    res = neighbor_iteration([Qseed], 2, mass=mass, algorithm='random', max_neighbors=500)
    auts = sorted(int(R.automorphism_group().order()) for R in res)
    roots = sorted(int(len(R.short_vector_list_up_to_length(2)[1])) for R in res)
    s = sum(QQ(1)/QQ(a) for a in auts)
    print(f"  p=2 neighbors: {len(res)} classes, |O|={auts}, #roots={roots}, sum1/|O|={s}, mass equality={s==mass}")
    assert s == mass
    all_res[name] = res

# verify explicit E7-glue is the non-A8 cyclic class
Qc1 = QuadraticForm(ZZ, Gc1); Qc1std = QuadraticForm(ZZ, Gc1)
print("E7-glue: det",Qc1.det(),"even",Qc1.is_even(),"roots",len(Qc1.short_vector_list_up_to_length(2)[1]),"aut",Qc1.automorphism_group().order(),"mass",Qc1.conway_mass())
assert Qc1.conway_mass()==QuadraticForm(ZZ,A8).conway_mass()
assert Qc1.automorphism_group().order()==5806080

# Standards: A8, E7-glue, E6+A2
std_G = {'A8': A8, 'E7glue': Gc1, 'E6A2': E6A2}
print("\n=== Part 3: invariants and Aut-lift image ===")

def q2_eq(a,b):
    d = a-b
    return (d/2).denominator()==1

def analyze(name, G, expected_aut, expected_roots):
    print(f"\n--- {name} ---")
    Q = QuadraticForm(ZZ, G)
    aut = int(Q.automorphism_group().order())
    roots = len(Q.short_vector_list_up_to_length(2)[1])
    print("det", Q.det(), "even", Q.is_even(), "roots", roots, "|O(L)|", aut)
    assert aut==expected_aut and roots==expected_roots and Q.det()==9 and Q.is_even()
    L = IntegralLattice(G)
    D = L.discriminant_group()
    els = list(D); n = len(els); idx = {tuple(x): i for i,x in enumerate(els)}
    print("D invariants", D.invariants(), "q2 values", sorted(set(x.q() for x in els)))
    # enumerate Aut(D,q)
    gens = list(D.gens())
    orders = [int(g.additive_order()) for g in gens]
    # coordinate map
    coord = {}
    for coeffs in product(*[range(o) for o in orders]):
        x = sum((coeffs[i]*gens[i] for i in range(len(gens))), D(0))
        coord[tuple(x)] = coeffs
    assert len(coord)==n
    Qauts=[]
    for imgs in product(els, repeat=len(gens)):
        # images should have order dividing orders[i]
        if any((orders[i] % int(imgs[i].additive_order())) != 0 for i in range(len(gens))): continue
        perm=[]
        ok=True
        for x in els:
            c=coord[tuple(x)]
            y=sum((c[i]*imgs[i] for i in range(len(gens))), D(0))
            perm.append(idx[tuple(y)])
        if len(set(perm))!=n: continue
        for i,x in enumerate(els):
            if not q2_eq(els[perm[i]].q(), x.q()): ok=False; break
        if ok: Qauts.append(tuple(perm))
    Qauts=sorted(set(Qauts))
    print("|Q|=|Aut(A_L,q_L)| =", len(Qauts))
    # action of O(L) generators on D
    ag = L.automorphisms()
    gensM = ag.gens()
    def act_perm(M):
        perm=[]
        for x in els:
            u = vector(QQ, x.lift())
            v = M*u
            found=None
            for j,y in enumerate(els):
                diff=vector(QQ,y.lift())-v
                if all(c.denominator()==1 for c in diff):
                    found=j; break
            assert found is not None
            perm.append(found)
        return tuple(perm)
    imgs_gen=[]
    for M in gensM:
        Mz = matrix(ZZ, M)
        p = act_perm(Mz)
        # verify q preserved
        for i,x in enumerate(els): assert q2_eq(els[p[i]].q(), x.q())
        imgs_gen.append(p)
    # closure of image
    def compose(p,q): return tuple(p[q[i]] for i in range(n))
    ident=tuple(range(n)); image={ident}
    frontier=[ident]
    while frontier:
        new=[]
        for p in frontier:
            for g in imgs_gen:
                r=compose(g,p)
                if r not in image:
                    image.add(r); new.append(r)
        frontier=new
    print("|image pi(O(L))| =", len(image), "Q order =", len(Qauts), "surjective =", image==set(Qauts))
    print("kernel |O_#(L)| =", aut//len(image))
    # find explicit section / involution checks
    return D, els, Qauts, image, aut

for name,G,ea,er in [('A8',A8,725760,72), ('E7glue',Gc1,5806080,126), ('E6A2',E6A2,1244160,78)]:
    analyze(name,G,ea,er)

# Explicit section for E6+A2: h=diag(-I6, I2) in E6+A2 basis
print("\n=== Explicit involution section for E6+A2 ===")
G = E6A2; L=IntegralLattice(G); D=L.discriminant_group(); els=list(D); idx={tuple(x):i for i,x in enumerate(els)}
h = block_diagonal_matrix(-identity_matrix(ZZ,6), identity_matrix(ZZ,2))
print("h^T G h == G:", h.T*G*h==G, " h^2=I:", h*h==identity_matrix(ZZ,8))
def act_perm(M, D, els, idx):
    perm=[]
    for x in els:
        v = M*vector(QQ,x.lift()); found=None
        for j,y in enumerate(els):
            diff=vector(QQ,y.lift())-v
            if all(c.denominator()==1 for c in diff): found=j; break
        assert found is not None; perm.append(found)
    return tuple(perm)
ph = act_perm(h,D,els,idx)
# compare with -I action
pmI = act_perm(-identity_matrix(ZZ,8),D,els,idx)
ident=tuple(range(len(els)))
print("pi(h) =", ph, " identity?", ph==ident, " equals pi(-I)?", ph==pmI)
print("h action on D: q-preserving:", all(q2_eq(els[ph[i]].q(), els[i].q()) for i in range(len(els))))
assert ph != ident and ph != pmI
print("\nALL CHECKS PASSED")
