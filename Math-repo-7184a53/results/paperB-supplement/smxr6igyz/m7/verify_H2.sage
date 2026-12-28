from sage.all import *
from collections import Counter
exec(open('structure_lib_ref.sage').read())

def cartan(name):
    return RootSystem([name[0], int(name[1:])]).cartan_matrix() if name[0] in 'ADE' and name[1:].isdigit() else None

E8=cartan('E8')
print("E8 Gram determinant:", E8.det())
# find two orthogonal simple roots
pair=None
for i in range(8):
    for j in range(i+1,8):
        if E8[i,j]==0:
            pair=(i,j); break
    if pair: break
print("orthogonal simple roots pair:", pair)
v=[0]*8; v[pair[0]]=1; v[pair[1]]=1
v=vector(ZZ,v)
assert (v*E8*v) % 2 == 0
print("v^2 =", v*E8*v, " => singular class in E8/2E8")

def sublattice_index2(E, v):
    """Basis rows of {x in Z^n : x^T E v = 0 mod 2}."""
    n=E.nrows(); c=[int((E*v)[i])%2 for i in range(n)]
    piv=next(i for i in range(n) if c[i]==1)
    rows=[]
    for j in range(n):
        if j==piv:
            row=[0]*n; row[j]=2; rows.append(row)
        else:
            row=[0]*n; row[j]=1; row[piv]=c[j]; rows.append(row)
    B=matrix(ZZ,rows)
    assert abs(B.det())==2
    return B


def analyze_generic(G, qdist):
    roots, simple, C, B = root_simple_data(G)
    comps=components_of_C(C); types=[]
    for comp in comps:
        Csub=C.matrix_from_rows_and_columns(comp,comp)
        types.append(ade_type_from_cartan(Csub))
    rankL=G.nrows()
    info={'nroots':len(roots),'rankR':len(simple),'rankL':rankL,'types':types,'C':C,'B':B}
    assert len(simple)==rankL, (len(simple),rankL)
    Binv=B.inverse(); A=discr_elements(C); Aset=set(A); gens=[]
    for i in range(rankL):
        v=vector(QQ,list(Binv.row(i))); c=vec_mod1(v)
        assert c in Aset
        gens.append(c)
    H=subgroup(gens,C); Hperp=orth_complement(A,C,H)
    assert len(Hperp)==len(A)//len(H), (len(Hperp),len(A),len(H))
    reps=[]; used=set()
    for x in Hperp:
        if x in used: continue
        reps.append(x)
        for h in H: used.add(add_mod1(x,h))
    assert len(reps)==len(Hperp)//len(H)
    qc=Counter(qval(C,x) for x in reps)
    assert qc==Counter(qdist), (qc, qdist)
    perms=graph_automorphisms(C); stab=[]
    for p in perms:
        P=perm_to_matrix(p); HP={vec_mod1(vector(QQ,list(x))*P) for x in H}
        if HP==H: stab.append(p)
    def coset_index(x):
        for i,rep in enumerate(reps):
            if add_mod1(x,neg_mod1(rep)) in H: return i
        raise RuntimeError('not found')
    action_perms=[]; action_nonTrivial=False
    for p in stab:
        P=perm_to_matrix(p); perm=[]
        for x in reps:
            y=vec_mod1(vector(QQ,list(x))*P); perm.append(coset_index(y))
        action_perms.append(perm)
        if perm!=list(range(len(reps))): action_nonTrivial=True
    info.update({'H_order':len(H),'A_R_order':len(A),'reps':reps,'H':H,
                 'out_order':len(perms),'stab_order':len(stab),'stab':stab,
                 'action_perms':action_perms,'action_nonTrivial':action_nonTrivial})
    return info


def action_on_D_simple(G,N):
    L=IntegralLattice(G); D=L.discriminant_group(); el=list(D)
    lifts=[vector(QQ,list(x.lift())) for x in el]
    def key(v): return tuple((v[i]-v[i].floor()) for i in range(len(v)))
    keys={key(v):i for i,v in enumerate(lifts)}
    perm=[]
    for v in lifts:
        w=N*v; k=key(w)
        if k not in keys: return None
        perm.append(keys[k])
    return perm

def analyze_lattice(G, name):
    print("---",name,"---")
    assert G.is_symmetric() and G.is_positive_definite() and all(G[i,i]%2==0 for i in range(G.nrows()))
    L=IntegralLattice(G); D=L.discriminant_group()
    print("rank",G.nrows(),"det",G.det(),"disc group",D.invariants(),"card",D.cardinality())
    qc=Counter(x.q() for x in D)
    print("q values (in Q/2Z):",dict(qc))
    assert D.cardinality()==4 and D.invariants()==(2,2)
    # H_2 has q values 0^3, 1/2 in Q/Z -> 0^3, 1 in Q/2Z
    assert qc==Counter({QQ(0):3, QQ(1):1}), qc
    info=analyze_generic(G, {QQ(0):3, QQ(1)/2:1})
    print("root system:",info['types'],"#roots",info['nroots'],"rankR",info['rankR'])
    print("|Out(R)|",info['out_order'],"|Stab_Out(H)|",info['stab_order'],"action_nontrivial",info['action_nonTrivial'])
    return info

# rank 8: L_{1,0} = D8 inside E8
B1=sublattice_index2(E8,v)
G8=B1*E8*B1.transpose()
info8=analyze_lattice(G8,"L_{1,0} (rank 8, index-2 sublattice of E8)")
assert info8['rankR']==8
# D8 root system check: 112 roots, det 4; identify type
assert info8['nroots']==112 and info8['types'][0][0]=='D8', info8['types']
assert info8['action_nonTrivial']
# explicit diagram involution of the D8 simple system found by analyze_generic
C8=info8['C']; B8=info8['B']
dperms=graph_automorphisms(C8)
assert len(dperms)==2
p=[x for x in dperms if x!=tuple(range(8))][0]
P=perm_to_matrix(p)
assert P.transpose()*C8*P==C8 and P*P==identity_matrix(ZZ,8)
P_L=B8.inverse()*P*B8
assert all(x in ZZ for x in P_L.list())
P_L=matrix(ZZ,P_L)
assert P_L*G8*P_L.transpose()==G8 and P_L*P_L==identity_matrix(ZZ,8)
Mcol=P_L.transpose()
assert Mcol.transpose()*G8*Mcol==G8 and Mcol*Mcol==identity_matrix(ZZ,8)
perm8=action_on_D_simple(G8,Mcol); assert perm8 is not None and perm8!=list(range(4))
print("explicit integral involution section on D8=L_{1,0}: diagram swap, action on A_L =",perm8)
print("=> L_{1,0}: A_L=H_2, Stab acts nontrivially => splits (explicit section verified)")

# rank 16: L_{2,0} inside E8^2 with v=(v,v)
E82=block_diagonal_matrix(E8,E8)
v2=vector(ZZ,list(v)+list(v))
assert (v2*E82*v2)%2==0
B2=sublattice_index2(E82,v2)
G16=B2*E82*B2.transpose()
info16=analyze_lattice(G16,"L_{2,0} (rank 16, index-2 sublattice of E8^2)")
assert info16['rankR']==16
from collections import Counter as C
types16=info16['types']
assert C([t[0] for t in types16])==C(['D8','D8']), types16
assert info16['nroots']==224
assert not info16['action_nonTrivial']
print("=> L_{2,0}: A_L=H_2, Stab acts trivially on A_L; O(L)=W(R)*Stab so image pi=1 => non-surjective")
print("CERTIFIED: same discriminant form H_2 (metabolic, c=0, s_min=8, tau=0): D8=L_{1,0} splits, L_{2,0} is non-surjective.")
