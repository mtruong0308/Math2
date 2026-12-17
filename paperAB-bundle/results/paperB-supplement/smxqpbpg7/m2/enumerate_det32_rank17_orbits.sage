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
def W_order(types):
    w=1
    for typ,rank in types:
        if typ.startswith('A'): w*=factorial(rank+1)
        elif typ.startswith('D'): w*=2**(rank-1)*factorial(rank)
        elif typ=='E6': w*=51840
        elif typ=='E7': w*=2903040
        elif typ=='E8': w*=696729600
    return w
def make_L_gram(C,gens_lifts):
    r=C.nrows(); D=lcm([x.denominator() for g in gens_lifts for x in g])
    rows=[]
    for i in range(r):
        row=[0]*r; row[i]=D; rows.append(row)
    for g in gens_lifts:
        rows.append([int(D*g[i]) for i in range(r)])
    Hmat=matrix(ZZ,rows).hermite_form(include_zero_rows=False)
    P=matrix(QQ,Hmat)/D
    G=matrix(ZZ,P*C*P.transpose()); assert all(x in ZZ for x in G.list())
    return matrix(ZZ,G)

# rank17 det32 noE8 root systems
factors=[]
for n in range(1,18): factors.append((f'A{n}',n,n+1))
for n in range(4,18): factors.append((f'D{n}',n,4))
factors += [('E6',6,3),('E7',7,2)]
def gen(rank,start,cur,out):
    if rank==0: out.append(tuple(cur)); return
    for i in range(start,len(factors)):
        name,r,d=factors[i]
        if r<=rank: gen(rank-r,i,cur+[i],out)
allrs=[]; gen(17,0,[],allrs)
det32=[]
for inds in allrs:
    types=tuple(sorted(factors[i][0] for i in inds))
    det=1
    for i in inds: det*=factors[i][2]
    if det==32: det32.append(types)
det32=sorted(set(det32))
print('det32 noE8 root systems:',len(det32))
all_classes=[]
for types in det32:
    C=block_diag([cartan_type(t) for t in types]); r=17
    A=discr_elements(C); perms=graph_automorphisms(C)
    zero=tuple(QQ(0) for _ in range(r)); zi=0 # A[0] should zero? find
    # ensure zero index
    zi=[i for i,x in enumerate(A) if x==zero][0]
    # isotropic order2 elements
    hs=[]
    for x in A:
        xv=vector(QQ,list(x))
        if x==zero: continue
        if all((2*xv[i]).denominator()==1 for i in range(r)) and qval(C,x)==0:
            hs.append(x)
    # orbits under perms
    hs_set=set(hs); orbits=[]; seen=set()
    def act_h(h,p):
        P=perm_to_matrix(p); return vec_mod1(vector(QQ,list(h))*P)
    for h in hs:
        if h in seen: continue
        orb=set()
        for p in perms: orb.add(act_h(h,p))
        # orbit of h under perms should size |Out|/|Stab(h)|; H={0,h} same as h
        orbits.append((h,orb)); seen |= orb
    exp=sum((n*(n+1) if t[0]=='A' else 2*n*(n-1) if t[0]=='D' else 72 if t=='E6' else 126 if t=='E7' else 0) for t in types for n in [int(t[1:]) if t[0] in 'AD' else 0])
    W=W_order([(t[0],int(t[1:])) if t[0] in 'AD' else (t,0) for t in types])
    print('====',types,'|A|',len(A),'Out',len(perms))
    for h,orb in orbits:
        H=subgroup([h],C)
        Hperp=orth_complement(A,C,H)
        reps=[]; used=set()
        for x in Hperp:
            if x in used: continue
            reps.append(x)
            for y in H: used.add(add_mod1(x,y))
        qs=Counter(qval(C,x) for x in reps)
        isD1=qs==Counter({QQ(0):3,QQ(1)/4:3,QQ(1)/2:1,QQ(3)/4:1})
        # stabilizer order = |Out|/|orbit|
        stab=len(perms)//len(orb)
        # action nontrivial: test one non-stabilizer? compute stabilizer perms
        stab_perms=[]
        for p in perms:
            P=perm_to_matrix(p); HP={vec_mod1(vector(QQ,list(x))*P) for x in H}
            if HP==H: stab_perms.append(p)
        def cidx(x):
            for i,rep in enumerate(reps):
                if add_mod1(x,neg_mod1(rep)) in H: return i
            raise RuntimeError
        acts=[]
        for p in stab_perms:
            P=perm_to_matrix(p)
            acts.append(tuple(cidx(vec_mod1(vector(QQ,list(x))*P)) for x in reps))
        nontriv=any(a!=tuple(range(8)) for a in acts)
        # involution in stab acting nontrivial
        inv_nontriv=False
        for p,a in zip(stab_perms,acts):
            seenv=[False]*r; ordp=1
            for i in range(r):
                if not seenv[i]:
                    l=0;j=i
                    while not seenv[j]: seenv[j]=True;j=p[j];l+=1
                    ordp=lcm(ordp,l)
            if ordp==2 and a!=tuple(range(8)): inv_nontriv=True
        G=make_L_gram(C,[h])
        nr=len(QuadraticForm(ZZ,G).short_vector_list_up_to_length(2)[1])
        full=(nr==exp)
        if full:
            cls={'types':list(types),'det':32,'h':[str(x) for x in h],'stab':int(stab),'nontriv':bool(nontriv),'inv_nontriv':bool(inv_nontriv),'roots':int(nr),'aut':str(W*stab),'W':str(W),'isD1':bool(isD1),'G':[[int(x) for x in row] for row in G.rows()]}
            all_classes.append(cls)
            print('  FULL orbit size',len(orb),'stab',stab,'nontriv',nontriv,'inv_nontriv',inv_nontriv,'isD1',isD1,'roots',nr,'aut',W*stab,'h',tuple(str(x) for x in h))
        else:
            print('  nonfull orbit size',len(orb),'stab',stab,'nontriv',nontriv,'isD1',isD1,'roots',nr)
print('TOTAL full-rank det32 rank17 classes:',len(all_classes))
json.dump(all_classes,open('rank17_det32_full_classes.json','w'))
