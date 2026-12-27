from sage.all import *
from collections import Counter, deque
import math, time, os, json, sys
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
    Hmat=matrix(ZZ,rows).hermite_form(include_zero_rows=False)
    P=matrix(QQ,Hmat)/D
    G=P*C*P.transpose(); assert all(x in ZZ for x in G.list())
    return matrix(ZZ,G)
MAXDET=int(os.environ.get('MAXDET','512'))
MAXOUT=int(os.environ.get('MAXOUT','10000'))
TIME_LIMIT=float(os.environ.get('TL','300'))
t0=time.time()

# generate rank17 noE8 det8m^2 <= MAXDET
factors=[]
for n in range(1,18): factors.append((f'A{n}',n,n+1))
for n in range(4,18): factors.append((f'D{n}',n,4))
factors += [('E6',6,3),('E7',7,2)]  # no E8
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
            n=int(t[1:]); o*= (1 if n==1 else 2)
        elif t.startswith('D'):
            n=int(t[1:]); o*= (6 if n==4 else 2)
        elif t=='E6': o*=2
        elif t in ('E7','E8'): o*=1
        o*=factorial(c)
    return o
cands=[]
for inds in allrs:
    types=[factors[i][0] for i in inds]
    det=1
    for i in inds: det*=factors[i][2]
    if det%8: continue
    q=det//8; s=math.isqrt(q)
    if s*s!=q or det>MAXDET: continue
    o=out_order(types)
    cnt=Counter(types)
    has4=any(c>=4 for c in cnt.values())
    if has4 and o<=MAXOUT:
        cands.append((tuple(sorted(types)),det,s,o))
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
    # addition table
    add=[[0]*nA for _ in range(nA)]
    for i,x in enumerate(A):
        for j,y in enumerate(A):
            add[i][j]=idx[add_mod1(x,y)]
    qs=[qval(C,x) for x in A]
    # Out permutations
    perms=graph_automorphisms(C)
    assert len(perms)==outord, (len(perms),outord)
    # build action tables on A indices for perms: perm[i][a]
    # optimize: only need for H images; precompute all
    act=[]
    for p in perms:
        P=perm_to_matrix(p)
        tab=[0]*nA
        for a,x in enumerate(A):
            y=vec_mod1(vector(QQ,list(x))*P)
            tab[a]=idx[y]
        act.append(tab)
    # enumerate isotropic subgroups of order m
    isotropic=[q==0 for q in qs]
    # bilinear integer? b(x,y) mod1 = (q(x+y)-q(x)-q(y)) mod1
    def is_orth(x,y):
        # x,y indices
        b=(qs[add[x][y]]-qs[x]-qs[y])
        return b in ZZ
    # closure of generator set indices
    def closure(gens):
        H={zi}
        changed=True
        while changed:
            changed=False
            for x in list(H):
                for g in gens:
                    y=add[x][g]
                    if y not in H:
                        H.add(y); changed=True
        return frozenset(H)
    # BFS levels of isotropic subgroups whose order divides m
    levels={1:{frozenset([zi])}}
    # enumerate by adding elements; build all subgroups with order dividing m up to m
    all_sub={frozenset([zi])}
    frontier=[frozenset([zi])]
    Hlist=[]
    while frontier:
        newf=[]
        for H in frontier:
            hord=len(H)
            if hord==m:
                Hlist.append(H); continue
            if m % hord !=0: continue
            # candidate x isotropic, orthogonal to H, not in H, and x is
            # allow adding; dedup
            for x in range(nA):
                if x in H or not isotropic[x]: continue
                # check orth with H
                ok=True
                for h in H:
                    if not is_orth(x,h): ok=False; break
                if not ok: continue
                H2=closure(list(H)+[x])
                if len(H2)>m or m%len(H2)!=0: continue
                if H2 not in all_sub:
                    all_sub.add(H2); newf.append(H2)
        frontier=newf
    print('  isotropic subgroups order',m,':',len(Hlist),' (all dividing:',len(all_sub),')',flush=True)
    # precompute Hperp for each H and check quotient Delta3^1
    good=[]
    for H in Hlist:
        Hlist_sorted=sorted(H)
        Hperp=[x for x in range(nA) if all(is_orth(x,h) for h in Hlist_sorted)]
        if len(Hperp)!=8*m: continue
        seen=set(); reps=[]
        for x in Hperp:
            if x in seen: continue
            reps.append(x)
            for h in Hlist_sorted:
                seen.add(add[x][h])
        if len(reps)!=8: continue
        dist=Counter(qs[x] for x in reps)
        if dist==Counter({QQ(0):3,QQ(1)/4:3,QQ(1)/2:1,QQ(3)/4:1}):
            good.append((H,Hperp,reps))
    print('  quotient Delta3^1 groups:',len(good),flush=True)
    # for each good H check full roots and stabilizer
    nfull=0
    for H,Hperp,reps in good:
        # build Gram from generator lifts: use elements of H as lifts? Need generators
        # pick minimal generators of H
        gens=[]; cur={zi}
        Hset=set(H)
        for x in sorted(H):
            if x not in cur:
                gens.append(x)
                # closure cur + x
                cur=set(closure(list(cur)+[x]))
                if len(cur)==len(H): break
        hvec=sum((vector(QQ,list(A[g])) for g in gens), vector(QQ,[0]*r))
        # for order2 H (m=2) only one gen; if multiple gens, H may order>2; need basis lifts that generate H; sum works only if H cyclic; use gens directly?
        # Instead construct L Gram by adding lifts of all nonzero H? H generated by gens; use gens lifts.
        # Build integer generating rows: D*I and D*lifts(g)
        # We'll compute using multiple glue rows HNF
        D=lcm([x.denominator() for g in gens for x in A[g]])
        rows=[]
        for i in range(r):
            row=[0]*r; row[i]=D; rows.append(row)
        for g in gens:
            rows.append([int(D*A[g][i]) for i in range(r)])
        Hmat=matrix(ZZ,rows).hermite_form(include_zero_rows=False)
        P=matrix(QQ,Hmat)/D; G=matrix(ZZ,P*C*P.transpose())
        nr=len(QuadraticForm(ZZ,G).short_vector_list_up_to_length(2)[1])
        exp=sum((n*(n+1) if t[0]=='A' else 2*n*(n-1) if t[0]=='D' else 72 if t=='E6' else 126 if t=='E7' else 0) for t in types for n in [int(t[1:]) if t[0] in 'AD' else 0])
        if nr!=exp: continue
        nfull+=1
        # stabilizer
        stab=[]
        for pi,tab in enumerate(act):
            img=frozenset(tab[x] for x in H)
            if img==H: stab.append(pi)
        # action on A_L = Hperp/H
        def cidx(x):
            for i,rep in enumerate(reps):
                if add[x][idx[neg_mod1(A[rep])]] in H: return i
            raise RuntimeError
        # compute action perms for stab
        acts=[]
        for pi in stab:
            tab=act[pi]
            acts.append(tuple(cidx(tab[x]) for x in reps))
        nontriv=any(a!=tuple(range(8)) for a in acts)
        # determine if any involution in stab acts nontrivially
        # Need permutation order in Out = order of p permutation
        inv_nontriv=False
        for pi,a in zip(stab,acts):
            p=perms[pi]
            # order of permutation p
            # compute lcm cycle lengths
            seen=[False]*r; ordp=1
            for i in range(r):
                if not seen[i]:
                    l=0; j=i
                    while not seen[j]:
                        seen[j]=True; j=p[j]; l+=1
                    ordp=lcm(ordp,l)
            if ordp==2 and a!=tuple(range(8)):
                inv_nontriv=True; break
        summary.append((types,det,len(stab),nontriv,inv_nontriv,nr))
        print('   FULL H stab',len(stab),'nontriv',nontriv,'inv_nontriv',inv_nontriv,'roots',nr,flush=True)
    print('  full-root groups:',nfull,flush=True)
print('SUMMARY count',len(summary),flush=True)
for s in summary:
    print(s,flush=True)
json.dump(summary,open('surj_small_summary.json','w'))
