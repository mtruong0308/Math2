# Exact certificate: definite rank 7 (Delta_3^2) and rank 9 (Delta_3^1)
# classification, mass completeness, structural orders and explicit sections.
# Run: sage certify_rank7_9.sage
from sage.all import *
from collections import Counter
exec(open('lib_lattice.sage').read())

print('='*78)
print('CERTIFICATE: definite rank 7 and rank 9, Delta_3^1 / Delta_3^2')
print('='*78)

def roots_of(G):
    Q=QuadraticForm(ZZ,G)
    sv=Q.short_vector_list_up_to_length(2)
    return [vector(ZZ,v) for lst in sv for v in lst if vector(ZZ,v)*G*vector(ZZ,v)==2]

def root_components(G):
    roots=roots_of(G); n=G.nrows()
    if not roots: return [], []
    Rm=matrix(ZZ,roots); Inn=Rm*G*Rm.transpose(); N=len(roots)
    par=list(range(N))
    def find(x):
        while par[x]!=x: par[x]=par[par[x]]; x=par[x]
        return x
    def uni(a,b):
        ra,rb=find(a),find(b)
        if ra!=rb: par[rb]=ra
    for i in range(N):
        for j in range(i+1,N):
            if Inn[i,j]!=0: uni(i,j)
    comps={}
    for i in range(N): comps.setdefault(find(i),[]).append(i)
    out=[]
    for inds in comps.values():
        rk=Rm[inds,:].rank(); nr=len(inds); typ='?'
        if rk==1 and nr==2: typ='A1'
        for k in range(2,20):
            if rk==k and nr==k*(k+1): typ=f'A{k}'
            if rk==k and nr==2*k*(k-1): typ=f'D{k}'
        if rk==6 and nr==72: typ='E6'
        if rk==7 and nr==126: typ='E7'
        if rk==8 and nr==240: typ='E8'
        out.append((typ,rk,nr))
    out.sort(key=lambda x:(-x[1],x[0]))
    return roots,out

def qdist_keys(G):
    D=IntegralLattice(G).discriminant_group()
    keys=disc_keys(IntegralLattice(G))[1]
    return Counter(qval_key(k,G) for k in keys)

def check_section(label,G,M,expect_delta):
    n=G.nrows()
    assert M.nrows()==n and M.ncols()==n
    assert all(x.denominator()==1 for x in M.list())
    assert M.transpose()*G*M==G, (label,'M^T G M != G')
    assert M*G*M.transpose()==G, (label,'M G M^T != G')
    assert M*M==identity_matrix(ZZ,n), (label,'M^2 != I')
    R=IntegralLattice(G); D=keys=None
    D,keys=disc_keys(R)
    idx={k:i for i,k in enumerate(keys)}
    perm=[]
    for k in keys:
        kp=matvec_row(k,M)
        assert kp in idx, (label,'does not preserve discriminant group')
        assert qval_key(kp,G)==qval_key(k,G), (label,'does not preserve q')
        perm.append(idx[kp])
    moved=[i for i,p in enumerate(perm) if p!=i]
    assert len(moved)>0, (label,'trivial action on A_L')
    # q distribution exact
    qd=qdist_keys(G)
    if expect_delta==1:
        assert qd==Counter({QQ(0):3,QQ(1)/4:3,QQ(1)/2:1,QQ(3)/4:1}), (label,qd)
    else:
        assert qd==Counter({QQ(0):3,QQ(1)/4:1,QQ(1)/2:1,QQ(3)/4:3}), (label,qd)
    print(f'  section {label}: M^T G M=G, M^2=I, A_L moved indices {moved} ({len(moved)} of 8), q-dist {dict(qd)}')
    return len(moved)

# ---------- matrices ----------
A1=cartan_A(1)
G7=block_diagonal_matrix([A1,cartan_D(6)])
G9a=block_diagonal_matrix([A1,A1,cartan_E7()])
G9b=block_diagonal_matrix([A1,cartan_D(8)])

cases=[
 ('rank7 A1+D6 (Delta_3^2)',G7,2,[('A1',1,2),('D6',6,60)],92160,QQ(1)/92160),
 ('rank9 A1^2+E7 (Delta_3^1)',G9a,1,[('E7',7,126),('A1',1,2),('A1',1,2)],23224320,QQ(17)/185794560),
 ('rank9 A1+D8 (Delta_3^1)',G9b,1,[('D8',8,112),('A1',1,2)],20643840,QQ(17)/185794560),
]

print('\n[1] Gram matrices, invariants, root systems, automorphism orders')
G_by_name={}
for name,G,dt,expect_roots,expect_aut,mass in cases:
    G_by_name[name]=G
    n=G.nrows()
    assert G.is_symmetric() and all(G[i,i]%2==0 for i in range(n))
    assert G.is_positive_definite() and abs(G.det())==8
    roots,comps=root_components(G)
    assert sorted(comps)==sorted(expect_roots), (name,comps)
    qd=qdist_keys(G)
    D=IntegralLattice(G).discriminant_group()
    assert tuple(D.invariants())==(2,2,2)
    if dt==1:
        assert qd==Counter({QQ(0):3,QQ(1)/4:3,QQ(1)/2:1,QQ(3)/4:1})
    else:
        assert qd==Counter({QQ(0):3,QQ(1)/4:1,QQ(1)/2:1,QQ(3)/4:3})
    aut=int(QuadraticForm(ZZ,G).number_of_automorphisms())
    assert aut==expect_aut, (name,aut,expect_aut)
    W=prod([factorial(rk) * 2**(rk-1) if typ.startswith('D') else (factorial(rk+1) if typ.startswith('A') else (2903040 if typ=='E7' else 696729600)) for typ,rk,nr in expect_roots])
    # structural O(L)=W(R)*|Out(R)| for L=R (these classes are root lattices)
    assert aut==2*W, (name,aut,W)
    print(f'  {name}: rank={n}, det={G.det()}, roots={len(roots)} {comps}, |O(L)|={aut}, mass={mass}')
    print('    Gram matrix:')
    for row in G.rows(): print('      ',row)

print('\n[2] Structural orders O(L)=W(R)xOut(R) and explicit sections')
# rank 7 section: D6 diagram involution, identity on A1
P6=diag_inv_D(6)
M7=embed_block(7,1,P6)
assert isometry_check(G7,M7)
print('  M7 ='); print(M7)
check_section('rank7 A1+D6',G7,M7,2)
# rank 9a: swap two A1 factors
M9a=block_swap(9,0,1,1)
assert isometry_check(G9a,M9a)
print('  M9a ='); print(M9a)
check_section('rank9 A1^2+E7',G9a,M9a,1)
# rank 9b: D8 diagram involution, identity on A1
P8=diag_inv_D(8)
M9b=embed_block(9,1,P8)
assert isometry_check(G9b,M9b)
print('  M9b ='); print(M9b)
check_section('rank9 A1+D8',G9b,M9b,1)

print('\n[3] Negative lattices: same matrices are sections')
for name,G,dt,M in [('rank7 -A1-D6 (Delta_3^1)',-G7,1,M7),
                    ('rank9 -A1^2-E7 (Delta_3^2)',-G9a,2,M9a),
                    ('rank9 -A1-D8 (Delta_3^2)',-G9b,2,M9b)]:
    assert (-G).is_positive_definite()
    check_section(name,G,M,dt)

print('\n[4] Completeness by exact Smith-Minkowski-Siegel mass')
m7=QuadraticForm(ZZ,G7).conway_mass()
print('  rank7 mass =',m7,' ; 1/|O(L)| =',QQ(1)/92160,' ; equality:',m7==QQ(1)/92160)
assert m7==QQ(1)/92160
m9=QuadraticForm(ZZ,G9a).conway_mass()
s9=QQ(1)/23224320+QQ(1)/20643840
print('  rank9 mass =',m9)
print('  1/|O(A1^2+E7)| + 1/|O(A1+D8)| =',s9,' ; equality:',m9==s9)
assert m9==s9
assert QuadraticForm(ZZ,G9b).conway_mass()==m9
print('  rank9 classes have distinct root systems (A1^2+E7 vs A1+D8), hence are non-isometric.')
print('  Since every isometry class in the genus contributes a positive 1/|O(L)| term,')
print('  mass equality certifies that these are ALL classes in the respective genera.')
print('\nAll rank 7 / rank 9 assertions passed.')
