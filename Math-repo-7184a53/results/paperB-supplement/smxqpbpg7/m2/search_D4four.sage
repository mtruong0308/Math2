from sage.all import *
from collections import Counter
import time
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
def closure_set(H,x,add):
    S=set(H); S.add(x); changed=True
    while changed:
        changed=False
        for a in list(S):
            for b in list(S):
                c=add[a][b]
                if c not in S: S.add(c); changed=True
    return frozenset(S)
def W_order(types):
    w=1
    for t in types:
        if t[0]=='A': n=int(t[1:]); w*=factorial(n+1)
        elif t[0]=='D': n=int(t[1:]); w*=2**(n-1)*factorial(n)
        elif t=='E6': w*=51840
        elif t=='E7': w*=2903040
        elif t=='E8': w*=696729600
    return w
types=('A1','D4','D4','D4','D4')
C=block_diag([cartan_type(t) for t in types]); r=17; m=8
A=discr_elements(C); nA=len(A); idx={x:i for i,x in enumerate(A)}
zero=tuple(QQ(0) for _ in range(r)); zi=idx[zero]
print('nA',nA,'m',m,flush=True)
add=[[0]*nA for _ in range(nA)]
for i,x in enumerate(A):
    for j,y in enumerate(A): add[i][j]=idx[add_mod1(x,y)]
qs=[qval(C,x) for x in A]
isotropic=[q==0 for q in qs]
bint=[[False]*nA for _ in range(nA)]
for i in range(nA):
    for j in range(nA): bint[i][j]=((qs[add[i][j]]-qs[i]-qs[j]) in ZZ)
t=time.time()
all_sub={frozenset([zi])}; frontier=[frozenset([zi])]; Hlist=[]
while frontier:
    newf=[]
    for H in frontier:
        if len(H)==m: Hlist.append(H); continue
        if m%len(H)!=0: continue
        Hl=list(H)
        for x in range(nA):
            if x in H or not isotropic[x]: continue
            if not all(bint[x][h] for h in Hl): continue
            H2=closure_set(Hl,x,add); l2=len(H2)
            if l2>m or m%l2!=0: continue
            if H2 not in all_sub: all_sub.add(H2); newf.append(H2)
    frontier=newf
print('subgroups order8:',len(Hlist),'time',time.time()-t,flush=True)
target=Counter({QQ(0):3,QQ(1)/4:3,QQ(1)/2:1,QQ(3)/4:1})
good=[]; fulls=[]
exp=sum((n*(n+1) if t[0]=='A' else 2*n*(n-1) if t[0]=='D' else 0) for t in types for n in [int(t[1:]) if t[0] in 'AD' else 0])
print('exp roots R',exp,flush=True)
for H in Hlist:
    Hl=sorted(H)
    Hperp=[x for x in range(nA) if all(bint[x][h] for h in Hl)]
    if len(Hperp)!=8*m: continue
    seen=set(); reps=[]
    for x in Hperp:
        if x in seen: continue
        reps.append(x)
        for h in Hl: seen.add(add[x][h])
    if len(reps)!=8: continue
    dist=Counter(qs[x] for x in reps)
    if dist!=target: continue
    good.append((H,Hperp,reps))
print('good quotient',len(good),flush=True)
# root check using generators
for H,Hperp,reps in good:
    gens=[]; cur={zi}
    for x in sorted(H):
        if x not in cur:
            gens.append(x); cur=set(closure_set(cur,x,add))
            if len(cur)==len(H): break
    D=lcm([x.denominator() for g in gens for x in A[g]])
    rows=[[D if i==j else 0 for j in range(r)] for i in range(r)]
    for g in gens: rows.append([int(D*A[g][i]) for i in range(r)])
    Hmat=matrix(ZZ,rows).hermite_form(include_zero_rows=False)
    P=matrix(QQ,Hmat)/D; G=matrix(ZZ,P*C*P.transpose())
    nr=len(QuadraticForm(ZZ,G).short_vector_list_up_to_length(2)[1])
    if nr==exp: fulls.append((H,Hperp,reps))
print('fulls',len(fulls),flush=True)
if fulls:
    perms=graph_automorphisms(C); print('Out perms',len(perms),flush=True)
    for H,Hperp,reps in fulls:
        stab=[]
        for pi,p in enumerate(perms):
            P=perm_to_matrix(p); HP={vec_mod1(vector(QQ,list(A[x]))*P) for x in H}
            if HP==H: stab.append(pi)
        print('full H stab',len(stab),'size orbit',len(perms)//len(stab),flush=True)
