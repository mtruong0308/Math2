from sage.all import *
from itertools import product
from sage.quadratic_forms.quadratic_form__neighbors import neighbor_iteration

def cartan_A(n):
    M = matrix(ZZ, n, n, 0)
    for i in range(n): M[i,i] = 2
    for i in range(n-1): M[i,i+1] = M[i+1,i] = -1
    return M
def cartan_E(n):
    if n == 6:
        G=[[2,0,-1,0,0,0],[0,2,0,-1,0,0],[-1,0,2,-1,0,0],[0,-1,-1,2,-1,0],[0,0,0,-1,2,-1],[0,0,0,0,-1,2]]
    if n == 7:
        G=[[2,0,-1,0,0,0,0],[0,2,0,-1,0,0,0],[-1,0,2,-1,0,0,0],[0,-1,-1,2,-1,0,0],[0,0,0,-1,2,-1,0],[0,0,0,0,-1,2,-1],[0,0,0,0,0,-1,2]]
    return matrix(ZZ,G)
def E8_cartan():
    return matrix(ZZ,[[2,-1,0,0,0,0,0,0],[-1,2,-1,0,0,0,0,0],[0,-1,2,-1,0,0,0,-1],[0,0,-1,2,-1,0,0,0],[0,0,0,-1,2,-1,0,0],[0,0,0,0,-1,2,-1,0],[0,0,0,0,0,-1,2,0],[0,0,-1,0,0,0,0,2]])

print("=== PART 1: finite quadratic modules of order 9 ===")
# cyclic C9
C9=CyclotomicField(9); z=C9.gen()
print("Cyclic C9: q_a(x)=a x^2/9, a unit mod 9")
for a in range(1,9):
    if gcd(a,9)!=1: continue
    G=sum(z**(a*k*k) for k in range(9))
    aut=[u for u in range(1,9) if gcd(u,9)==1 and (u*u-1)%9==0]
    print(f"  a={a}: Gauss sum G={G}, |Aut(q_a)|={len(aut)}, square-class={a%3}")
    assert G in (3,-3)
# C3^2
F3=GF(3)
print("Non-cyclic C3^2: symmetric nonzero-det matrices A over F3, q_A(x)=x^T A x/3")
for name,A in [('hyperbolic xy/3',matrix(F3,[[0,2],[2,0]])),('anisotropic (x^2+y^2)/3',matrix(F3,[[1,0],[0,1]]))]:
    qvals=[QQ(int(vector(F3,[x1,x2])*A*vector(F3,[x1,x2])))/3 for x1 in range(3) for x2 in range(3)]
    G=sum(z**(3*int(q*3)) for q in qvals)
    aut=0
    for a,b,c,d in product(range(3),repeat=4):
        M=matrix(F3,[[a,b],[c,d]])
        if M.det()==0: continue
        if all((M*vector(F3,[x1,x2]))*A*(M*vector(F3,[x1,x2])) == vector(F3,[x1,x2])*A*vector(F3,[x1,x2]) for x1 in range(3) for x2 in range(3)):
            aut+=1
    print(f"  {name}: Gauss sum G={G}, |Aut|={aut}, beta={0 if G==3 else 4}")
    assert G in (3,-3)

# allowed forms have beta = signature mod 8 = 0 mod 8 -> cyclic both classes, hyperbolic only
print("Allowed for rank 8 positive definite (signature 8 = 0 mod 8): cyclic a=1 mod3, cyclic a=2 mod3, hyperbolic C3^2.")

print("\n=== PART 2: explicit representatives and genus enumeration ===")
A8=cartan_A(8); E6A2=block_diagonal_matrix([cartan_E(6),cartan_A(2)])
# cyc1 = E7 glue
E7=cartan_E(7); gvec=vector(QQ,[0,-1/2,0,0,-1/2,0,1/2]); ip=E7*gvec
Gc1=matrix(QQ,8,8,0); Gc1[:7,:7]=E7
for i in range(7): Gc1[i,7]=ip[i]; Gc1[7,i]=ip[i]
Gc1[7,7]=6; Gc1=matrix(ZZ,Gc1)
# cyc2 = E8 index-3 sublattice with v=[1,0,1,0,0,0,0,0]
E8=E8_cartan(); v=vector(ZZ,[1,0,1,0,0,0,0,0]); form=[sum(v[j]*E8[j,i] for j in range(8)) for i in range(8)]
M=matrix(ZZ,[form+[-3]]); K=M.right_kernel().basis_matrix(); B=matrix(ZZ,8,8,[list(K.row(i)[:8]) for i in range(8)])
G84=B*E8*B.transpose()
print("explicit E7-glue Gram matrix Gc1 ="); print(Gc1)
print("explicit cyc2 Gram matrix G84 ="); print(G84)

seeds=[('cyc_a1',A8),('cyc_a2',G84),('hyperbolic',E6A2)]
genus_classes={}
for name,seed in seeds:
    Q=QuadraticForm(ZZ,seed); mass=Q.conway_mass()
    set_random_seed(20261217)
    res=neighbor_iteration([Q],2,mass=mass,algorithm='random',max_neighbors=500)
    auts=sorted(int(R.automorphism_group().order()) for R in res)
    roots=sorted(int(len(R.short_vector_list_up_to_length(2)[1])) for R in res)
    s=sum(QQ(1)/QQ(a) for a in auts)
    print(f"genus {name}: seed mass={mass}, p=2 neighbour classes={len(res)}, |O|={auts}, #roots={roots}, sum 1/|O|={s}, mass equality={s==mass}")
    assert s==mass
    genus_classes[name]=res
# confirm Gc1 lies in cyc_a1 genus and is isometric to one neighbor class
assert QuadraticForm(ZZ,Gc1).conway_mass()==QuadraticForm(ZZ,A8).conway_mass()
assert any(QuadraticForm(ZZ,Gc1).is_globally_equivalent_to(R) for R in genus_classes['cyc_a1'])
assert QuadraticForm(ZZ,Gc1).automorphism_group().order()==5806080

# ---------- PART 3: invariants, Aut(D,q), image, sections ----------
print("\n=== PART 3: invariants of the four classes ===")
def q_lift(x): return QQ(x.q().lift())
def qeq(a,b):
    d=a-b
    return (d/2).denominator()==1

def analyze(name, G, expected_aut, expected_roots):
    print(f"\n--- {name} ---")
    Q=QuadraticForm(ZZ,G); aut=int(Q.automorphism_group().order()); roots=len(Q.short_vector_list_up_to_length(2)[1])
    print("det",Q.det(),"even",Q.is_even(),"root_count",roots,"|O(L)|",aut)
    assert Q.det()==9 and Q.is_even() and aut==expected_aut and roots==expected_roots
    L=IntegralLattice(G); D=L.discriminant_group(); els=list(D); n=len(els); idx={tuple(x):i for i,x in enumerate(els)}
    print("A_L invariants",D.invariants(),"q2-values",sorted(set(q_lift(x) for x in els)))
    # Aut(D,q)
    gens=list(D.gens()); orders=[int(g.additive_order()) for g in gens]
    coord={}
    for coeffs in product(*[range(o) for o in orders]):
        x=sum((coeffs[i]*gens[i] for i in range(len(gens))),D(0)); coord[tuple(x)]=coeffs
    Qauts=[]
    for imgs in product(els,repeat=len(gens)):
        if any(orders[i]%int(imgs[i].additive_order())!=0 for i in range(len(gens))): continue
        perm=[]
        for x in els:
            c=coord[tuple(x)]; y=sum((c[i]*imgs[i] for i in range(len(gens))),D(0)); perm.append(idx[tuple(y)])
        if len(set(perm))!=n: continue
        if all(qeq(q_lift(els[perm[i]]),q_lift(els[i])) for i in range(n)): Qauts.append(tuple(perm))
    Qauts=sorted(set(Qauts))
    print("|Q|=|Aut(A_L,q_L)| =",len(Qauts))
    # image of O(L)
    def act_perm(M):
        perm=[]
        for x in els:
            vv=M.transpose()*vector(QQ,x.lift()); found=None
            for j,y in enumerate(els):
                diff=vector(QQ,y.lift())-vv
                if all(c.denominator()==1 for c in diff): found=j; break
            assert found is not None; perm.append(found)
        return tuple(perm)
    imgs_gen=[act_perm(matrix(ZZ,MM)) for MM in L.automorphisms().gens()]
    def comp(p,q): return tuple(p[q[i]] for i in range(n))
    ident=tuple(range(n)); image={ident}; frontier=[ident]
    while frontier:
        new=[]
        for p in frontier:
            for g in imgs_gen:
                r=comp(g,p)
                if r not in image: image.add(r); new.append(r)
        frontier=new
    print("|pi(O(L))| =",len(image),"surjective =",set(image)==set(Qauts),"kernel order =",aut//len(image))
    assert set(image)==set(Qauts)
    # -I action
    pI=act_perm(-identity_matrix(ZZ,8)); print("pi(-I) nontrivial =",pI!=ident)
    return D,els,Qauts

for name,G,ea,er in [('A8 (cyclic a=1)',A8,725760,72),('E7-glue (cyclic a=1)',Gc1,5806080,126),('L84 (cyclic a=2)',G84,645120,84),('E6+A2 (hyperbolic)',E6A2,1244160,78)]:
    analyze(name,G,ea,er)

# explicit section for E6+A2
print("\n=== Explicit section matrix for E6+A2 ===")
G=E6A2; L=IntegralLattice(G); D=L.discriminant_group(); els=list(D); idx={tuple(x):i for i,x in enumerate(els)}
h=block_diagonal_matrix(-identity_matrix(ZZ,6),identity_matrix(ZZ,2))
def act_perm_std(M):
    perm=[]
    for x in els:
        vv=M.transpose()*vector(QQ,x.lift()); found=None
        for j,y in enumerate(els):
            diff=vector(QQ,y.lift())-vv
            if all(c.denominator()==1 for c in diff): found=j; break
        assert found is not None; perm.append(found)
    return tuple(perm)
ph=act_perm_std(h); pI=act_perm_std(-identity_matrix(ZZ,8)); ident=tuple(range(len(els)))
print("h^T G h=G:",h.T*G*h==G,"h^2=I:",h*h==identity_matrix(ZZ,8),"pi(h)=",ph,"pi(h)!=1,-1:",ph!=ident and ph!=pI)
assert ph!=ident and ph!=pI
print("\nALL CERTIFICATE CHECKS PASSED")
