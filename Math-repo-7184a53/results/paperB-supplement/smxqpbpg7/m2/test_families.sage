from sage.all import *
from collections import Counter
exec(open('/workspace/nucleus/work/projects/p-c6a1dcc3e5bb4da2af0a733bdeb9dfe5/repo/.ultramath/smxqoiwhk/m2/structure_lib.sage').read())

def cartan_type(t):
    if t[0]=='A': return RootSystem(['A',int(t[1:])]).cartan_matrix()
    if t[0]=='D': return RootSystem(['D',int(t[1:])]).cartan_matrix()
    if t[0]=='E': return RootSystem(['E',int(t[1:])]).cartan_matrix()
def block_diag(mats):
    n=sum(M.nrows() for M in mats); B=matrix(ZZ,n,n,0); s=0
    for M in mats:
        r=M.nrows(); B[s:s+r,s:s+r]=M; s+=r
    return B
def spinor_short(n,offset=0):
    # in simple-root coordinates of D_n: 1/2 at 1,3,...,n-3 and at n
    v=[QQ(0)]*n
    for i in range(1,n-2,2): v[i-1]=QQ(1)/2
    v[n-1]=QQ(1)/2
    return v
def spinor_long(n,offset=0):
    v=[QQ(0)]*n
    for i in range(1,n,2): v[i-1]=QQ(1)/2
    return v
def vector_class(n):
    v=[QQ(0)]*n; v[n-2]=QQ(1)/2; v[n-1]=QQ(1)/2; return v
def E7_gen():
    # find nontrivial class lift of E7 discriminant
    C=cartan_type('E7'); A=discr_elements(C); zero=tuple(QQ(0) for _ in range(7))
    for x in A:
        if x!=zero: return list(x)
def E7_q():
    C=cartan_type('E7'); g=E7_gen(); return qval(C,g)

def analyze_R(types, blocks_h, label):
    mats=[cartan_type(t) for t in types]
    C=block_diag(mats); r=C.nrows()
    h=[]
    for blk in blocks_h: h+=list(blk)
    h=vector(QQ,h)
    assert len(h)==r
    # check in dual: h*C integral
    hC=h*C
    assert all(x in ZZ for x in hC), (label,'not dual',hC)
    # order 2 and isotropic
    assert all((2*h[i]).denominator()==1 for i in range(r))
    assert qval(C,tuple(h))==0, (label,'q not0',qval(C,tuple(h)))
    # subgroup H order2
    A=discr_elements(C); zero=tuple(QQ(0) for _ in range(r)); hh=vec_mod1(h)
    H=subgroup([hh],C); assert len(H)==2
    Hperp=orth_complement(A,C,H)
    reps=[]; used=set()
    for x in Hperp:
        if x in used: continue
        reps.append(x)
        for y in H: used.add(add_mod1(x,y))
    qs=Counter(qval(C,x) for x in reps)
    isD1=qs==Counter({QQ(0):3,QQ(1)/4:3,QQ(1)/2:1,QQ(3)/4:1})
    isD2=qs==Counter({QQ(0):3,QQ(1)/4:1,QQ(1)/2:1,QQ(3)/4:3})
    # Out and stabilizer
    perms=graph_automorphisms(C)
    stab=[]
    for p in perms:
        P=perm_to_matrix(p)
        HP={vec_mod1(vector(QQ,list(x))*P) for x in H}
        if HP==H: stab.append(p)
    # action
    def cidx(x):
        for i,rep in enumerate(reps):
            if add_mod1(x,neg_mod1(rep)) in H: return i
        raise RuntimeError
    acts=[]
    for p in stab:
        P=perm_to_matrix(p)
        acts.append([cidx(vec_mod1(vector(QQ,list(x))*P)) for x in reps])
    nontriv=any(a!=list(range(8)) for a in acts)
    # root count of L via Gram
    D=lcm([x.denominator() for x in h])
    rows=[]
    for i in range(r):
        row=[0]*r; row[i]=D; rows.append(row)
    rows.append([int(D*h[i]) for i in range(r)])
    HH=matrix(ZZ,rows).hermite_form(include_zero_rows=False)
    P=matrix(QQ,HH)/D; G=P*C*P.transpose(); G=matrix(ZZ,G)
    nr=len(QuadraticForm(ZZ,G).short_vector_list_up_to_length(2)[1])
    exp=sum((n*(n+1) if t[0]=='A' else 2*n*(n-1) if t[0]=='D' else 72 if t=='E6' else 126 if t=='E7' else 240 if t=='E8' else 0) for t in types for n in [int(t[1:]) if t[0] in 'AD' else 0])
    print(f'{label}: types={types} rank={r} det={C.det()} q={qval(C,tuple(h))} D1={isD1} D2={isD2} Out={len(perms)} stab={len(stab)} nontriv={nontriv} roots={nr} expR={exp} full={nr==exp}',flush=True)
    return C,h,G,nr,len(perms),len(stab),nontriv

print('E7 gen',E7_gen(),'q',E7_q())
# Family I j=0,1,2: D_{10+8j} + A1 + D6; h=(s_short(n),0,s_short(6))
for j in range(3):
    n=10+8*j
    analyze_R(['D%d'%n,'A1','D6'], [spinor_short(n), [0], spinor_short(6)], 'FamI j=%d n=%d'%(j,n))
# Family II j=0,1,2: E7 + A1 + A1 + D_{8+8j}; h=(g_E7,1/2,0,s_short(n))
for j in range(3):
    n=8+8*j
    analyze_R(['E7','A1','A1','D%d'%n], [E7_gen(), [QQ(1)/2], [0], spinor_short(n)], 'FamII j=%d n=%d'%(j,n))
# Family III j=1,2: E7 + D_m + D_n with m+n=10+8j, even >=6 distinct
for j in [1,2]:
    S=10+8*j
    pairs=[]
    for m in range(6,S-5):
        n=S-m
        if m%2==0 and n%2==0 and m>=6 and n>=6 and m!=n:
            pairs.append((min(m,n),max(m,n)))
    for (m,n) in sorted(set(pairs)):
        analyze_R(['E7','D%d'%m,'D%d'%n], [E7_gen(), spinor_short(m), spinor_short(n)], 'FamIII j=%d (%d,%d)'%(j,m,n))
