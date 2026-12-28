from sage.all import *
import json
from collections import Counter
exec(open('rank15_common.sage').read())
exec(open('structure_lib.sage').read())

def action_on_D(G, N):
    # N is a column-action matrix: x -> N*x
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
            assert k in keys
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
    return w

print('================ RANK 7 ================')
G7=block_diagonal_matrix([A1, cartan_D(6)])
print('seed L = A_1 + D_6, Gram matrix:', G7.rows())
assert G7.det()==8 and G7.is_positive_definite() and all(G7[i,i]%2==0 for i in range(7))
L7=IntegralLattice(G7); D7=L7.discriminant_group()
qc7=Counter(x.q() for x in D7)
print('A_L invariants',D7.invariants(),'Sage q-values (in Q/2Z):',dict(qc7))
assert D7.invariants()==(2,2,2) and D7.cardinality()==8
# Delta_3^2 in Q/2Z: 0^3, 1/2^1, 1^1, 3/2^3
assert qc7==Counter({QQ(0):3, QQ(3)/2:3, QQ(1):1, QQ(1)/2:1})
mass7=QuadraticForm(ZZ,G7).conway_mass()
aut7=QuadraticForm(ZZ,G7).number_of_automorphisms()
roots7=len(QuadraticForm(ZZ,G7).short_vector_list_up_to_length(2)[1])
print('mass =',mass7,' |O(L)| =',aut7,' #roots =',roots7)
assert mass7==QQ(1)/QQ(92160) and aut7==92160 and roots7==62
assert QQ(1)/QQ(aut7)==mass7
print('Singleton certified: 1/|O(L)| = genus mass =',mass7)
info7=analyze_class(G7)
print('root system:',info7['types'],' |Out(R)| =',info7['out_order'],' |Stab| =',info7['stab_order'],' action nontrivial:',info7['action_nonTrivial'])
assert sorted(info7['types'])==sorted([('A1',1),('D6',6)])
W7=W_order(info7['types']); assert aut7==W7*info7['stab_order']
assert info7['stab_order']==2 and info7['action_nonTrivial']
p7=[p for p in info7['stab'] if p!=tuple(range(7))][0]
P7=perm_to_matrix(p7); B7=info7['B']
M7row=B7.inverse()*P7*B7
assert all(x in ZZ for x in M7row.list())
M7=matrix(ZZ,M7row).transpose()
assert M7.transpose()*G7*M7==G7 and M7*M7==identity_matrix(ZZ,7)
perm7=action_on_D(G7,M7)
assert perm7 is not None and perm7!=list(range(8))
ng7,nt7,_=direct_generator_action(G7); assert nt7
print('explicit section M7 verified, action on A_L =',perm7)
print('direct O(L) generators:',ng7,'nontrivial:',len(nt7))
print()

print('================ RANK 9 ================')
data9=json.load(open('rank9_grams.json'))
assert len(data9)==2
sum9=QQ(0); rc9=[]
sections9=[]; tables9=[]
for d in data9:
    idx=d['idx']; G=matrix(ZZ,d['G'])
    assert G.nrows()==9 and G.is_symmetric() and G.is_positive_definite() and G.det()==8
    assert all(G[i,i]%2==0 for i in range(9))
    L=IntegralLattice(G); D=L.discriminant_group()
    qc=Counter(x.q() for x in D)
    # Delta_3^1 in Q/2Z: 0^3, (1/2)^3, 1^1, (3/2)^1
    assert D.cardinality()==8 and D.invariants()==(2,2,2)
    assert qc==Counter({QQ(0):3, QQ(1)/2:3, QQ(1):1, QQ(3)/2:1}), (idx,qc)
    assert QuadraticForm(ZZ,G).CS_genus_symbol_list()==QuadraticForm(ZZ,matrix(ZZ,data9[0]['G'])).CS_genus_symbol_list()
    aut=QuadraticForm(ZZ,G).number_of_automorphisms()
    assert aut==ZZ(d['aut'])
    roots=len(QuadraticForm(ZZ,G).short_vector_list_up_to_length(2)[1])
    assert roots==d['nroots']
    rc9.append(roots); sum9+=QQ(1)/QQ(aut)
    info=analyze_class(G)
    assert info['rankR']==9
    qdist=Counter(qval(info['C'],x) for x in info['reps'])
    assert qdist==Counter({QQ(0):3, QQ(1)/4:3, QQ(1)/2:1, QQ(3)/4:1}), qdist
    # every root integral combination of simple roots
    for rt in [vector(QQ,list(r)) for r in QuadraticForm(ZZ,G).short_vector_list_up_to_length(2)[1]]:
        cv=info['B'].transpose().solve_right(rt)
        assert all(x in ZZ for x in cv) and vector(QQ,cv)*info['B']==rt
    types=info['types']; W=W_order(types)
    assert aut==W*info['stab_order']
    assert info['stab_order']==2 and info['action_nonTrivial']
    p=[p for p in info['stab'] if p!=tuple(range(9))][0]
    P=perm_to_matrix(p); B=info['B']; Mrow=B.inverse()*P*B
    assert all(x in ZZ for x in Mrow.list())
    M=matrix(ZZ,Mrow).transpose()
    assert M.transpose()*G*M==G and M*M==identity_matrix(ZZ,9)
    perm=action_on_D(G,M); assert perm is not None and perm!=list(range(8))
    ng,nt,_=direct_generator_action(G); assert nt
    sections9.append((idx,M,perm))
    typestr=' + '.join(t for t,_ in types)
    tables9.append((idx,typestr,roots,aut,W,info['out_order'],info['stab_order'],aut//2,perm))
    print('class',idx,': R =',typestr,'(#roots',roots,') det=8, A_L=Delta_3^1, |O(L)| =',aut,'= |W|*|Stab| =',W,'*',info['stab_order'])
    print('   pi surjective; explicit section M verified; action on A_L =',perm)
    print('   direct O(L) generators:',ng,'nontrivial:',len(nt))
print('root counts:',rc9,'distinct:',len(set(rc9))==2)
assert len(set(rc9))==2
def cartan_E7():
    return matrix(ZZ,[[2,-1,0,0,0,0,0],[-1,2,-1,0,0,0,0],[0,-1,2,-1,0,0,-1],[0,0,-1,2,-1,0,0],[0,0,0,-1,2,-1,0],[0,0,0,0,-1,2,0],[0,0,-1,0,0,0,2]])
mass9=QuadraticForm(ZZ,block_diagonal_matrix([A1,A1,cartan_E7()])).conway_mass()
print('sum 1/|O(L)| =',sum9,' genus mass =',mass9)
assert mass9==QQ(17)/QQ(185794560) and sum9==mass9
print('Exact mass equality certified => rank-9 genus has exactly these 2 classes.')
print()

# write files
with open('small_ranks_grams.txt','w') as f:
    f.write('Rank 7: L = A_1 + D_6 (unique class)\n'+str(G7)+'\n\n')
    f.write('Rank 9: the 2 positive definite even lattices with A_L = Delta_3^1\n')
    for d in data9:
        f.write('\n=== rank 9 class %d (#roots=%d, |O|=%s) ===\n' % (d['idx'],d['nroots'],d['aut']))
        f.write(str(matrix(ZZ,d['G']))+'\n')
with open('small_ranks_sections.txt','w') as f:
    f.write('Sections for rank 7 and rank 9 (M^T G M=G, M^2=I, nontrivial on A_L)\n\n')
    f.write('=== rank 7 (A_1 + D_6) ===\n'+str(M7)+'\naction on A_L: '+str(perm7)+'\n\n')
    for idx,M,perm in sections9:
        f.write('=== rank 9 class %d ===\n'%idx+str(M)+'\naction on A_L: '+str(perm)+'\n\n')
print('SUMMARY RANK 7: 1 class, A_1+D_6, |O|=92160, split, section action',perm7)
print('SUMMARY RANK 9: 2 classes:',[(t[0],t[1],t[2],t[3]) for t in tables9],'all split')
print('CERTIFICATE SMALL RANKS OK')
