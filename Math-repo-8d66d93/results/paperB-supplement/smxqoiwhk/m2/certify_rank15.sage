from sage.all import *
import json
from collections import Counter
exec(open('rank15_common.sage').read())
exec(open('structure_lib.sage').read())

def action_on_D(G, N):
    # N is a column-action matrix: x -> N*x on lifts in Q^n
    L=IntegralLattice(G); D=L.discriminant_group()
    el=list(D)
    lifts=[vector(QQ,list(x.lift())) for x in el]
    def frac_key(v): return tuple((v[i]-v[i].floor()) for i in range(len(v)))
    keys={frac_key(v):i for i,v in enumerate(lifts)}
    perm=[]
    for v in lifts:
        w=N*v
        k=frac_key(w)
        if k not in keys: return None
        perm.append(keys[k])
    return perm

def direct_generator_action(G):
    L=IntegralLattice(G); D=L.discriminant_group()
    el=list(D)
    lifts=[vector(QQ,list(x.lift())) for x in el]
    def frac_key(v): return tuple((v[i]-v[i].floor()) for i in range(len(v)))
    keys={frac_key(v):i for i,v in enumerate(lifts)}
    A=L.orthogonal_group(); gens=A.gens()
    nontriv=[]; allperms=[]
    for g in gens:
        M=matrix(QQ,g.matrix())
        perm=[]
        for v in lifts:
            w=M.transpose()*v
            k=frac_key(w)
            assert k in keys, 'generator does not preserve discriminant group'
            perm.append(keys[k])
        allperms.append(perm)
        if perm!=list(range(len(el))): nontriv.append(perm)
    return len(gens), nontriv, allperms

def W_order(types):
    w=1
    for typ,rank in types:
        if typ.startswith('A'): w*=factorial(rank+1)
        elif typ.startswith('D'): w*=2**(rank-1)*factorial(rank)
        elif typ=='E6': w*=51840
        elif typ=='E7': w*=2903040
        elif typ=='E8': w*=696729600
        else: raise RuntimeError(typ)
    return w

# ---------- 1. exact genus mass and verification of the 9 stored classes ----------
Qseed=QuadraticForm(ZZ,G15_SEED)
mass=Qseed.conway_mass()
print('SEED: A1 + D6 + E8, rank 15, det', G15_SEED.det())
print('genus mass =', mass)
assert mass == QQ(3773551)/QQ(385648863215616000)
data=json.load(open('rank15_grams.json'))
assert len(data)==9
print('number of stored classes:', len(data))
print()
print('=== Verification of the 9 classes in the genus ===')
sum_inv=QQ(0); rootcounts=[]
genus_symbols_seed=Qseed.CS_genus_symbol_list()
for d in data:
    idx=d['idx']; G=matrix(ZZ,d['G'])
    assert G.nrows()==15 and G.ncols()==15
    assert G.is_symmetric()
    assert all(G[i,i]%2==0 for i in range(15))
    assert G.is_positive_definite()
    assert G.det()==8
    L=IntegralLattice(G); D=L.discriminant_group()
    assert D.cardinality()==8
    assert D.invariants()==(2,2,2)
    qc=Counter(x.q() for x in D)
    # Sage q values lie in Q/2Z; Delta_3^2 = {0^3,(1/4)^1,(1/2)^1,(3/4)^3} in Q/Z
    # corresponds to 2*q in Q/2Z: {0^3,1/2,1,3/2^3}
    assert qc==Counter({QQ(0):3, QQ(3)/2:3, QQ(1):1, QQ(1)/2:1}), (idx,qc)
    assert QuadraticForm(ZZ,G).CS_genus_symbol_list()==genus_symbols_seed
    aut=QuadraticForm(ZZ,G).number_of_automorphisms()
    assert aut==ZZ(d['aut'])
    roots=len(QuadraticForm(ZZ,G).short_vector_list_up_to_length(2)[1])
    assert roots==d['nroots']
    rootcounts.append(roots)
    sum_inv += QQ(1)/QQ(aut)
    print('class',idx,': det=8, even, pos.def., A_L = Delta_3^2, #roots =',roots,', |O(L)| =',aut)
assert len(set(rootcounts))==9, 'root counts must be distinct to prove non-isometry'
print('root counts distinct:', sorted(rootcounts))
print('sum 1/|O(L)| =', sum_inv)
print('genus mass    =', mass)
assert sum_inv==mass
print('EXACT MASS EQUALITY: True  => the 9 classes exhaust the genus.')
print()

# ---------- 2. structural / splitting analysis ----------
print('=== Structural and splitting analysis ===')
table=[]
sections=[]  # (idx, M, perm)
direct_summary={}
for d in data:
    idx=d['idx']; G=matrix(ZZ,d['G'])
    aut=ZZ(d['aut'])
    ngens, nontriv, allperms = direct_generator_action(G)
    direct_summary[idx]=(ngens,len(nontriv),nontriv[0] if nontriv else None)
    if idx==0:
        # Special class: R = A_13 has rank 13, K = [[8,-2],[-2,4]] rank 2, [L:R+K]=7
        roots,simple,C,B=root_simple_data(G)
        assert len(simple)==13
        assert C.det()==14
        # every root is an integral combination of the chosen simple roots
        for rt in roots:
            cvec=B.transpose().solve_right(vector(QQ,list(rt)))
            assert all(x in ZZ for x in cvec) and vector(QQ,cvec)*B==vector(QQ,list(rt))
        # identify A13
        assert all((B*G*B.transpose())==C for _ in [0])
        Mmat=G*B.transpose(); ker=Mmat.left_kernel_matrix()
        K=matrix(ZZ,[[ZZ(x) for x in row] for row in ker.rows()]).saturation()
        GK=K*G*K.transpose()
        assert GK==matrix(ZZ,[[8,-2],[-2,4]])
        assert len(QuadraticForm(ZZ,GK).short_vector_list_up_to_length(2)[1])==0
        BK=matrix(ZZ,list(B.rows())+list(K.rows()))
        assert abs(BK.det())==7
        # gluing H in A_R + A_K
        BKi=BK.inverse()
        def mod1(t): return tuple(x-x.floor() for x in t)
        AR=discr_elements(C)
        AK=IntegralLattice(GK).discriminant_group()
        AKel=[mod1(vector(QQ,list(x.lift()))) for x in AK]
        def addpair(a,b): return (add_mod1(a[0],b[0]), add_mod1(a[1],b[1]))
        zero=(tuple(QQ(0) for _ in range(13)),tuple(QQ(0) for _ in range(2)))
        HP={zero}
        def mul(g,k):
            r=zero
            for _ in range(k): r=addpair(r,g)
            return r
        for i in range(15):
            row=BKi.row(i); g=(mod1(row[:13]),mod1(row[13:]))
            for k in range(1,7): HP.add(mul(g,k))
        assert len(HP)==7
        def qpair(p): return qval(C,p[0]) + (vector(QQ,list(p[1]))*GK*vector(QQ,list(p[1]))/2)
        assert all(qpair(h) in ZZ for h in HP)
        All=[(a,k) for a in AR for k in AKel]
        Hperp=[x for x in All if all((vector(QQ,list(x[0]))*C*vector(QQ,list(h[0])) + vector(QQ,list(x[1]))*GK*vector(QQ,list(h[1]))) in ZZ for h in HP)]
        assert len(Hperp)==56
        reps=[]; used=set()
        for x in Hperp:
            if x in used: continue
            reps.append(x)
            for h in HP: used.add(addpair(x,h))
        assert len(reps)==8
        qs=Counter()
        for x in reps:
            q=qpair(x); qs[q-q.floor()]+=1
        assert qs==Counter({QQ(0):3, QQ(1)/4:1, QQ(1)/2:1, QQ(3)/4:3})
        # Out(A13)=C2 and O(K)=V4; stabilizer S has order 4, |O| = 14! * 4
        perms=graph_automorphisms(C); assert len(perms)==2
        p_outer=[p for p in perms if p!=tuple(range(13))][0]
        Pouter=perm_to_matrix(p_outer)
        Gp=IntegralLattice(GK).orthogonal_group()
        gensK=[matrix(QQ,g.matrix()) for g in Gp.gens()]
        OKels=[identity_matrix(QQ,2),-identity_matrix(QQ,2),gensK[1],-gensK[1]]
        def actR(x,P): return mod1(vector(QQ,list(x))*P)
        def actK(x,M): return mod1(vector(QQ,list(x))*M)
        S=[]
        for Pr in [identity_matrix(ZZ,13),Pouter]:
            for M in OKels:
                if all((actR(h[0],Pr),actK(h[1],M)) in HP for h in HP): S.append((Pr,M))
        assert len(S)==4
        assert aut == factorial(14)*4
        # explicit involution section: identity on R, M_K = [[1,1],[0,-1]] on K
        MK=matrix(ZZ,[[1,1],[0,-1]])
        D=block_diagonal_matrix(identity_matrix(ZZ,13),MK)
        Mrow=BK.inverse()*D*BK
        assert all(x in ZZ for x in Mrow.list())
        M=matrix(ZZ,Mrow).transpose()   # column-action convention N^T G N = G
        assert M.transpose()*G*M==G and M*M==identity_matrix(ZZ,15)
        perm=action_on_D(G,M); assert perm is not None and perm!=list(range(8))
        sections.append((idx,M,perm))
        W=factorial(14); stab=4
        table.append((idx,'A_13 + rank-2 K([[8,-2],[-2,4]])',182,aut,W,len(perms),stab,aut//2,'surjective','split',perm))
        print('class 0: rankR=13, R=A_13, K=[[8,-2],[-2,4]] det 28, |H|=7, |S|=4, |O|=14!*4 =',aut)
        print('   section M = BK^{-1} diag(I_13, [[1,1],[0,-1]]) BK, integral, M G M^T=G, M^2=I')
        print('   action on A_L =',perm)
        continue
    # full-rank root system classes 1..8
    info=analyze_class(G)
    assert info['rankR']==15
    assert info['AL_iso']==True
    # every root is an integral combination of the chosen simple roots
    GQ=QuadraticForm(ZZ,G)
    roots_all=[vector(QQ,list(r)) for r in GQ.short_vector_list_up_to_length(2)[1]]
    Bfull=info['B']
    for rt in roots_all:
        cvec=Bfull.transpose().solve_right(rt)
        assert all(x in ZZ for x in cvec) and vector(QQ,cvec)*Bfull==rt
    types=info['types']; W=W_order(types)
    aut_s=ZZ(d['aut'])
    assert aut_s==W*info['stab_order'], (idx,aut_s,W,info['stab_order'])
    surj = info['action_nonTrivial']
    assert surj == (info['stab_order']>1)
    nz=[p for p in info['stab'] if p!=tuple(range(15))]
    if surj:
        assert len(nz)==1
        p=nz[0]; P=perm_to_matrix(p)
        B=info['B']
        Mrow=B.inverse()*P*B
        assert all(x in ZZ for x in Mrow.list())
        M=matrix(ZZ,Mrow).transpose()   # column-action convention N^T G N = G
        assert M.transpose()*G*M==G and M*M==identity_matrix(ZZ,15)
        perm=action_on_D(G,M); assert perm is not None and perm!=list(range(8))
        sections.append((idx,M,perm))
        # direct generator check must also show surjectivity
        assert direct_summary[idx][1]>0
        split='split'
    else:
        # no section: prove stabilizer trivial and O(L)=W(R)
        assert info['stab_order']==1
        assert direct_summary[idx][1]==0
        perm=None
        split='NON-SURJECTIVE (pi=1, non-split)'
    typestr=' + '.join('%s'%t for t,_ in types)
    # glue generator for H (order 2 for classes 1-4, trivial for 5-8)
    hgen=None
    if len(info['H'])>1:
        nzH=[h for h in info['H'] if any(x!=0 for x in h)]
        assert len(nzH)==1
        hgen=nzH[0]
    table.append((idx,typestr,info['nroots'],aut_s,W,info['out_order'],info['stab_order'], (aut_s//2 if surj else aut_s), ('surjective' if surj else 'trivial'), split, perm))
    print('class',idx,': R =',typestr,' (#roots',info['nroots'],')')
    print('   |O(L)| =',aut_s,'= |W(R)|*|Stab| =',W,'*',info['stab_order'],' |Out(R)| =',info['out_order'])
    print('   pi image:', 'C_2 (surjective)' if surj else '1 (trivial)', '| O_# order =', (aut_s//2 if surj else aut_s))
    if surj:
        print('   explicit involution section M (simple-root permutation p =',p,') verified; action on A_L =',perm)
    else:
        print('   stabilizer of H in Out(R) is trivial; direct O(L) generators act trivially on A_L')
        print('   glue H generator in A_R coordinates:', hgen)
    print()

# ---------- 3. write output files ----------
with open('gram_matrices.txt','w') as f:
    f.write('Gram matrices of the 9 positive definite even rank-15 lattices with A_L = Delta_3^2\n')
    f.write('(in the bases produced by generate_rank15.sage; each is 15 x 15, det 8)\n\n')
    for d in data:
        G=matrix(ZZ,d['G'])
        f.write('=== class %d  (|O| = %s, #roots = %d) ===\n' % (d['idx'], d['aut'], d['nroots']))
        f.write(str(G)+'\n\n')
with open('sections.txt','w') as f:
    f.write('Explicit integral involution sections M in O(L)\\O_#(L) for the split rank-15 classes\n')
    f.write('Convention: M^T G M = G (column action), M^2 = I, and M acts nontrivially on A_L = L^v/L.\n')
    f.write('Each matrix is written in the basis of the corresponding Gram matrix in gram_matrices.txt.\n\n')
    for idx,M,perm in sections:
        f.write('=== class %d ===\n' % idx)
        f.write(str(M)+'\n')
        f.write('action on the 8 classes of A_L (order as in Sage discriminant_group): %s\n\n' % perm)

print('=== SUMMARY TABLE ===')
print('idx | root system | #roots | |O(L)| | |W(R)| | |Out(R)| | |Stab| | |O_#(L)| | pi image | splitting')
for row in table:
    idx,typ,nr,aut,W,out,stab,onum,pistr,split,perm=row
    print(idx,'|',typ,'|',nr,'|',aut,'|',W,'|',out,'|',stab,'|',onum,'|',pistr,'|',split)
print()
print('All assertions passed. Classes with explicit sections:', [idx for idx,_,_ in sections])
print('Non-surjective classes:', [row[0] for row in table if row[8]=='trivial'])
assert len(sections)==8
assert [row[0] for row in table if row[8]=='trivial']==[4]
print('CERTIFICATE OK')
