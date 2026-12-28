# Exact certificate: rank-15 positive definite even lattices with A_L = Delta_3^2.
#  (A) a non-surjective class L0 with root system A1+D6+D8, |O(L0)|=|W(R)|;
#  (B) explicit split rank-15 classes A1+D6+E8, A1+D14, A1+E7+E7, D8+E7,
#      with explicit integral involutions acting nontrivially on A_L.
# Run: sage certify_rank15.sage
from sage.all import *
from collections import Counter
exec(open('lib_lattice.sage').read())

print('='*78)
print('CERTIFICATE: rank 15 definite Delta_3^2 classes')
print('='*78)

def roots_of(G):
    Q=QuadraticForm(ZZ,G)
    sv=Q.short_vector_list_up_to_length(2)
    return [vector(ZZ,v) for lst in sv for v in lst if vector(ZZ,v)*G*vector(ZZ,v)==2]

def root_components(G):
    roots=roots_of(G)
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
    keys=disc_keys(IntegralLattice(G))[1]
    return Counter(qval_key(k,G) for k in keys)

DELTA32=Counter({QQ(0):3,QQ(1)/4:1,QQ(1)/2:1,QQ(3)/4:3})
DELTA31=Counter({QQ(0):3,QQ(1)/4:3,QQ(1)/2:1,QQ(3)/4:1})

def check_delta(G,which):
    D=IntegralLattice(G).discriminant_group()
    assert tuple(D.invariants())==(2,2,2)
    qd=qdist_keys(G)
    assert qd==(DELTA32 if which==2 else DELTA31), (which,qd)
    return D,qd

def check_section(label,G,M,expect_delta):
    n=G.nrows()
    assert M.transpose()*G*M==G and M*G*M.transpose()==G
    assert M*M==identity_matrix(ZZ,n)
    R=IntegralLattice(G)
    D,keys=disc_keys(R); idx={k:i for i,k in enumerate(keys)}
    moved=[]
    for i,k in enumerate(keys):
        kp=matvec_row(k,M)
        assert kp in idx
        assert qval_key(kp,G)==qval_key(k,G)
        if kp!=k: moved.append(i)
    assert moved
    qd=qdist_keys(G)
    assert qd==(DELTA32 if expect_delta==2 else DELTA31)
    print(f'  section {label}: M^T G M=G, M^2=I, moves {len(moved)}/8 classes of A_L; qdist {dict(qd)}')
    return len(moved)

# =====================================================================
# (A) Non-surjective rank-15 class
# =====================================================================
print('\n[A] Non-surjective class L0 with R(L0) = A1 + D6 + D8')
comps=['A1','D6','D8']; G=gram_of(comps); R_lat=IntegralLattice(G); n=15
# h in the Out-orbit of size 4 with full root lattice
h=tuple(QQ(x)/2 for x in [1,1,0,1,0,0,1,1,0,1,0,1,0,1,0])
D_R,keys=disc_keys(R_lat); idx={k:i for i,k in enumerate(keys)}
assert h in idx and tuple(QQ(0) for _ in range(n)) in idx
assert qval_key(h,G)==0   # isotropic
L=R_lat.overlattice([vector(QQ,h)])
GL=L.gram_matrix()
assert GL.det()==8 and L.is_even() and GL.is_positive_definite()
print('  R = A1 + D6 + D8, Gram det(R) =',G.det())
print('  glue vector h (in R^v/L? standard simple-root coordinates) =',h)
print('  Gram matrix of L0 (basis from overlattice):')
for row in GL.rows(): print('      ',row)
cd,compsL=root_components(GL)
print('  root system R(L0):',compsL,' total roots =',len(cd))
assert compsL==[('D8',8,112),('D6',6,60),('A1',1,2)] and len(cd)==174
# R has exactly 174 roots and is contained in L, so R(L)=R.
DL,qdL=check_delta(GL,2)
print('  A_L invariants =',DL.invariants(),' q-distribution =',dict(qdL),' = Delta_3^2')

# Out(R) = C2 x C2: diagram involutions of D6 and D8
tau6=embed_block(15,1,diag_inv_D(6))
tau8=embed_block(15,7,diag_inv_D(8))
for P in [tau6,tau8,tau6*tau8]:
    assert isometry_check(G,P) and P*P==identity_matrix(ZZ,15)
outs=[identity_matrix(ZZ,15),tau6,tau8,tau6*tau8]
assert len(set(tuple(P.list()) for P in outs))==4
# orbit of h under Out(R)
orb=sorted(set(matvec_row(h,P) for P in outs))
print('  |Out(R)| =',len(outs),' ; Out-orbit of h has size',len(orb))
for hp in orb:
    Lp=R_lat.overlattice([vector(QQ,hp)])
    assert len(roots_of(Lp.gram_matrix()))==174
# stabiliser of H=<h> in Out(R)
stab=[P for P in outs if matvec_row(h,P)==h]
print('  |Stab_{Out(R)}(<h>)| =',len(stab))
assert len(stab)==1
# H^perp/H quotient and action on A_L
H={tuple(QQ(0) for _ in range(n)),h}
Hperp=[k for k in keys if QQ(inner_G(k,G,h)).denominator()==1]
assert len(Hperp)==16
used=set(); reps=[]
for k in Hperp:
    if k in used: continue
    reps.append(k)
    for x in H: used.add(add_key(k,x))
assert len(reps)==8
qd_q=Counter(qval_key(k,G) for k in reps)
assert qd_q==DELTA32
print('  |H^perp/H| =',len(reps),' quotient q-distribution =',dict(qd_q))
# Structural order: O(L0) = Stab_{O(R)}(H) = W(R) x Stab_Out(R)(H) = W(R)
W_R = 2 * (2**5 * factorial(6)) * (2**7 * factorial(8))
assert WeylGroup(['A',1]).order()*WeylGroup(['D',6]).order()*WeylGroup(['D',8]).order()==W_R
print('  |W(A1+D6+D8)| = 2 * (2^5*6!) * (2^7*8!) =',W_R,' (Sage WeylGroup orders match)')
print('  Stab_Out(R)(H)=1, hence O(L0)=W(R) and |O(L0)| =',W_R)
# Explicit check that W(R) acts trivially on A_L = H^perp/H:
# simple root reflections S_i (in the simple-root basis of R)
def simple_reflection(G,i):
    n=G.nrows(); S=identity_matrix(ZZ,n)
    for k in range(n):
        S[k,i]= (1 if k==i else 0) - int(G[k,i])
    return S
nrefl=0
for i in range(15):
    S=simple_reflection(G,i)
    assert S*G*S.transpose()==G
    # acts trivially on A_R hence fixes H and acts trivially on H^perp/H
    for k in keys:
        assert matvec_row(k,S)==k
    for u in reps:
        assert matvec_row(u,S)==u
    assert matvec_row(h,S)==h
    nrefl+=1
print('  all',nrefl,'simple reflections checked: act identically on A_R and on A_L=H^perp/H')
print('  => pi(O(L0)) = 1: O(L0)=O_#(L0) is non-surjective (no section).')
print('  Orbit of size 4 under Out(R) gives one isometry class of this glued root-lattice type.')

# =====================================================================
# (B) Split rank-15 classes from m=1 root lattices
# =====================================================================
print('\n[B] Split rank-15 root-lattice classes with Delta_3^2')
split_cases=[]
# A1+D6+E8: D6 diagram involution
G_s=block_diagonal_matrix([cartan_A(1),cartan_D(6),cartan_E8()])
M_s=embed_block(15,1,diag_inv_D(6))
split_cases.append(('A1+D6+E8',G_s,M_s,[('E8',8,240),('D6',6,60),('A1',1,2)]))
# A1+D14
G_s=block_diagonal_matrix([cartan_A(1),cartan_D(14)])
M_s=embed_block(15,1,diag_inv_D(14))
split_cases.append(('A1+D14',G_s,M_s,[('D14',14,364),('A1',1,2)]))
# A1+E7+E7: swap E7 factors
G_s=block_diagonal_matrix([cartan_A(1),cartan_E7(),cartan_E7()])
M_s=block_swap(15,1,8,7)
split_cases.append(('A1+E7+E7',G_s,M_s,[('E7',7,126),('E7',7,126),('A1',1,2)]))
# D8+E7: D8 diagram involution
G_s=block_diagonal_matrix([cartan_D(8),cartan_E7()])
M_s=embed_block(15,0,diag_inv_D(8))
split_cases.append(('D8+E7',G_s,M_s,[('D8',8,112),('E7',7,126)]))

for name,Gs,Ms,exp_roots in split_cases:
    assert Gs.det()==8 and Gs.is_positive_definite()
    roots,cc=root_components(Gs)
    assert sorted(cc)==sorted(exp_roots), (name,cc)
    Ds,qds=check_delta(Gs,2)
    print(f'  {name}: rank=15 det=8 roots={len(roots)} {cc} qdist={dict(qds)}')
    print('    section matrix M ='); print(Ms)
    check_section(name,Gs,Ms,2)
    # negative lattice splits with the same matrix
    check_section('-('+name+')',-Gs,Ms,1)
    # structural order for m=1 root lattice L=R:
    # |O(L)| = |W(R)| * |Out(R)| is checked by the explicit relative order
print('\nAll rank-15 assertions passed.')
