from sage.all import *
from collections import Counter
import math, time, os, json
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
MAXDET=int(os.environ.get('MAXDET','512'))
MAXOUT=int(os.environ.get('MAXOUT','20000'))
MINDET=int(os.environ.get('MINDET','0'))
TIME_LIMIT=float(os.environ.get('TL','400'))
t0=time.time()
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
def out_order(types):
    cnt=Counter(types); o=1
    for t,c in cnt.items():
        if t.startswith('A'):
            n=int(t[1:]); fo=(1 if n==1 else 2)
        elif t.startswith('D'):
            n=int(t[1:]); fo=(6 if n==4 else 2)
        elif t=='E6': fo=2
        else: fo=1
        o*=fo**c*factorial(c)
    return o
cands=[]
for inds in allrs:
    types=tuple(sorted(factors[i][0] for i in inds))
    det=1
    for i in inds: det*=factors[i][2]
    if det%8: continue
    q=det//8; s=math.isqrt(q)
    if s*s!=q or det>MAXDET or det<MINDET: continue
    o=out_order(types); cnt=Counter(types)
    if any(c>=4 for c in cnt.values()) and o<=MAXOUT:
        cands.append((types,det,s,o))
cands=sorted(set(cands))
print('candidates:',len(cands),flush=True)
summary=[]

for types,det,m,outord in cands:
    if time.time()-t0>TIME_LIMIT:
        print('TIME LIMIT at',types,flush=True); break
    print('=== R',types,'det',det,'m',m,'Out',outord,'elapsed',round(time.time()-t0,1),flush=True)
    C=block_diag([cartan_type(t) for t in types]); r=17
    A=discr_elements(C); nA=len(A); assert nA==det
    idx={x:i for i,x in enumerate(A)}
    zero=tuple(QQ(0) for _ in range(r)); zi=idx[zero]
    add=[[0]*nA for _ in range(nA)]
    for i,x in enumerate(A):
        row=add[i]
        for j,y in enumerate(A): row[j]=idx[add_mod1(x,y)]
    qs=[qval(C,x) for x in A]
    # isotropic subgroup enumeration
    isotropic=[q==0 for q in qs]
    # bilinear integrality table maybe precompute bint[i][j]
    bint=[[False]*nA for _ in range(nA)]
    for i in range(nA):
        for j in range(nA):
            bint[i][j]=((qs[add[i][j]]-qs[i]-qs[j]) in ZZ)
    def closure_set(H, x):
        # H frozenset/iterable, add x, return frozenset
        S=set(H); S.add(x)
        changed=True
        while changed:
            changed=False
            for a in list(S):
                for b in list(S):
                    c=add[a][b]
                    if c not in S:
                        S.add(c); changed=True
        return frozenset(S)
    all_sub={frozenset([zi])}; frontier=[frozenset([zi])]; Hlist=[]
    while frontier:
        newf=[]
        for H in frontier:
            hord=len(H)
            if hord==m:
                Hlist.append(H); continue
            if m % hord !=0: continue
            Hl=list(H)
            for x in range(nA):
                if x in H or not isotropic[x]: continue
                if not all(bint[x][h] for h in Hl): continue
                H2=closure_set(Hl,x)
                l2=len(H2)
                if l2>m or m%l2!=0: continue
                if H2 not in all_sub:
                    all_sub.add(H2); newf.append(H2)
        frontier=newf
    print('  isotropic subgroups order',m,':',len(Hlist),flush=True)
    # filter quotient Delta3^1
    good=[]
    target=Counter({QQ(0):3,QQ(1)/4:3,QQ(1)/2:1,QQ(3)/4:1})
    for H in Hlist:
        Hl=sorted(H)
        # Hperp via bint: x orthogonal to all h in H (generators enough? all H maybe; use generators later)
        Hperp=[x for x in range(nA) if all(bint[x][h] for h in Hl)]
        if len(Hperp)!=8*m: continue
        seen=set(); reps=[]
        for x in Hperp:
            if x in seen: continue
            reps.append(x)
            for h in Hl: seen.add(add[x][h])
        if len(reps)!=8: continue
        dist=Counter(qs[x] for x in reps)
        if dist==target: good.append((H,Hperp,reps))
    print('  quotient Delta3^1 groups:',len(good),flush=True)
    fulls=[]
    exp=sum((n*(n+1) if t[0]=='A' else 2*n*(n-1) if t[0]=='D' else 72 if t=='E6' else 126 if t=='E7' else 0) for t in types for n in [int(t[1:]) if t[0] in 'AD' else 0])
    for H,Hperp,reps in good:
        # minimal generators: use elements not in closure
        gens=[]; cur={zi}
        for x in sorted(H):
            if x not in cur:
                gens.append(x); cur=set(closure_set(cur,x))
                if len(cur)==len(H): break
        D=lcm([x.denominator() for g in gens for x in A[g]])
        rows=[]
        for i in range(r):
            row=[0]*r; row[i]=D; rows.append(row)
        for g in gens:
            rows.append([int(D*A[g][i]) for i in range(r)])
        Hmat=matrix(ZZ,rows).hermite_form(include_zero_rows=False)
        P=matrix(QQ,Hmat)/D; G=matrix(ZZ,P*C*P.transpose())
        nr=len(QuadraticForm(ZZ,G).short_vector_list_up_to_length(2)[1])
        if nr==exp:
            fulls.append((H,Hperp,reps))
    print('  full-root groups:',len(fulls),flush=True)
    if not fulls:
        summary.append((types,det,m,outord,0,0,0)); continue
    # NOW compute Out action fast via coordinate permutation
    perms=graph_automorphisms(C)
    assert len(perms)==outord, (len(perms),outord)
    # coordinate reorder: y_j = x_{p^{-1}(j)}
    act=[]
    for p in perms:
        pinv=[0]*r
        for i,j in enumerate(p): pinv[j]=i
        # map tuple x to tuple(x[pinv[j]] for j)
        tab=[0]*nA
        for a,x in enumerate(A):
            y=tuple(x[pinv[j]] for j in range(r))
            tab[a]=idx[y]
        act.append(tab)
    for H,Hperp,reps in fulls:
        stab=[]
        for pi,tab in enumerate(act):
            if frozenset(tab[x] for x in H)==H: stab.append(pi)
        def cidx(x):
            for i,rep in enumerate(reps):
                rn=neg_mod1(A[rep])
                if add[x][idx[rn]] in H: return i
            raise RuntimeError
        acts=[tuple(cidx(act[pi][x]) for x in reps) for pi in stab]
        nontriv=any(a!=tuple(range(8)) for a in acts)
        inv_nontriv=False
        for pi,a in zip(stab,acts):
            p=perms[pi]
            seen=[False]*r; ordp=1
            for i in range(r):
                if not seen[i]:
                    l=0; j=i
                    while not seen[j]: seen[j]=True; j=p[j]; l+=1
                    ordp=lcm(ordp,l)
            if ordp==2 and a!=tuple(range(8)): inv_nontriv=True; break
        summary.append((types,det,m,outord,len(stab),nontriv,inv_nontriv))
        print('   FULL H stab',len(stab),'nontriv',nontriv,'inv_nontriv',inv_nontriv,flush=True)
    if time.time()-t0>TIME_LIMIT:
        print('TIME LIMIT after candidate',flush=True); break
print('DONE elapsed',round(time.time()-t0,1),'summary',len(summary),flush=True)
for s in summary: print(s,flush=True)
json.dump([[int(x) if isinstance(x,(Integer,int)) else str(x) for x in row] for row in summary],open('surj_small2_summary.json','w'))
