from sage.all import *
from collections import Counter
import math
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
def make_L_gram(C,h):
    r=C.nrows(); D=lcm([x.denominator() for x in h])
    rows=[]
    for i in range(r):
        row=[0]*r; row[i]=D; rows.append(row)
    rows.append([int(D*h[i]) for i in range(r)])
    H=matrix(ZZ,rows).hermite_form(include_zero_rows=False)
    P=matrix(QQ,H)/D
    G=P*C*P.transpose(); assert all(x in ZZ for x in G.list())
    return matrix(ZZ,G)
def W_order(types):
    w=1
    for typ,rank in types:
        if typ.startswith('A'): w*=factorial(rank+1)
        elif typ.startswith('D'): w*=2**(rank-1)*factorial(rank)
        elif typ=='E6': w*=51840
        elif typ=='E7': w*=2903040
        elif typ=='E8': w*=696729600
    return w

# generate all rank17 compositions with det32, no E8
factors=[]
for n in range(1,18): factors.append((f'A{n}',n,n+1))
for n in range(4,18): factors.append((f'D{n}',n,4))
factors += [('E6',6,3),('E7',7,2),('E8',8,1)]
def gen(rank,start,cur,out):
    if rank==0: out.append(tuple(cur)); return
    for i in range(start,len(factors)):
        name,r,d=factors[i]
        if r<=rank: gen(rank-r,i,cur+[i],out)
allrs=[]; gen(17,0,[],allrs)
det32=[]
for inds in allrs:
    types=[factors[i][0] for i in inds]
    det=1
    for i in inds: det*=factors[i][2]
    if det==32: det32.append(types)
print('det32 rank17 root systems:',len(det32))
for types in det32:
    print('---',types)
    C=block_diag([cartan_type(t) for t in types]); r=17
    A=discr_elements(C); perms=graph_automorphisms(C)
    zero=tuple(QQ(0) for _ in range(r))
    hs=[]
    for x in A:
        xv=vector(QQ,list(x))
        if x==zero: continue
        if all((2*xv[i]).denominator()==1 for i in range(r)) and qval(C,x)==0:
            hs.append(x)
    found=[]
    for h in hs:
        H=subgroup([h],C)
        if len(H)!=2: continue
        Hperp=orth_complement(A,C,H)
        reps=[]; used=set()
        for x in Hperp:
            if x in used: continue
            reps.append(x)
            for hh in H: used.add(add_mod1(x,hh))
        qs=Counter(qval(C,x) for x in reps)
        isD1=qs==Counter({QQ(0):3,QQ(1)/4:3,QQ(1)/2:1,QQ(3)/4:1})
        if not isD1: continue
        # stabilizer perms
        stab=[]
        for p in perms:
            P=perm_to_matrix(p)
            HP={vec_mod1(vector(QQ,list(x))*P) for x in H}
            if HP==H: stab.append(p)
        # action on A_L
        def cidx(x):
            for i,rep in enumerate(reps):
                if add_mod1(x,neg_mod1(rep)) in H: return i
            raise RuntimeError
        acts=[]
        for p in stab:
            P=perm_to_matrix(p)
            acts.append([cidx(vec_mod1(vector(QQ,list(x))*P)) for x in reps])
        nontriv=any(a!=list(range(8)) for a in acts)
        G=make_L_gram(C,h)
        nroots=len(QuadraticForm(ZZ,G).short_vector_list_up_to_length(2)[1])
        # expected roots of R
        exp=sum((n*(n+1) if t[0]=='A' else 2*n*(n-1) if t[0]=='D' else 72 if t=='E6' else 126 if t=='E7' else 240 if t=='E8' else 0) for t in types for n in [int(t[1:]) if t[0] in 'AD' else 0])
        full=(nroots==exp)
        found.append((tuple(str(x) for x in h),len(stab),nontriv,nroots,full))
    # summarize
    print('  total isotropic order2:',len(hs),'Delta3^1 glue count:',len(found))
    for f in found:
        print('   stab',f[1],'nontriv',f[2],'roots',f[3],'full',f[4],'h',f[0])
