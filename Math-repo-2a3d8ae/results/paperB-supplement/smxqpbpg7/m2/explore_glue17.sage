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

def make_L_gram(C, h):
    r=C.nrows()
    from math import gcd
    dens=[x.denominator() for x in h]
    D=lcm(dens)
    rows=[]
    for i in range(r):
        row=[0]*r; row[i]=D; rows.append(row)
    rows.append([int(D*h[i]) for i in range(r)])
    M=matrix(ZZ,rows)
    # row module basis: use HNF of transpose? Try M.hermite_form()
    H=M.hermite_form(include_zero_rows=False)
    P=matrix(QQ,H)/D
    G=P*C*P.transpose()
    assert all(x in ZZ for x in G.list())
    return matrix(ZZ,G)

def analyze_R(name, types):
    C=block_diag([cartan_type(t) for t in types])
    r=C.nrows()
    L=IntegralLattice(C); D=L.discriminant_group()
    el=list(D); lifts=[vector(QQ,list(x.lift())) for x in el]
    A=discr_elements(C)
    # Out permutations via graph automorphisms
    perms=graph_automorphisms(C)
    print('====',name,'rank',r,'det',C.det(),'|A_R|',len(A),'|Out|',len(perms))
    # elements of order 2 isotropic
    hs=[]
    for x in A:
        if x==tuple(QQ(0) for _ in range(r)): continue
        xv=vector(QQ,list(x))
        if 2*xv in [vector(QQ,[round(y) for y in 2*xv])]: pass
        # order dividing 2: 2x integral
        if all((2*xv[i]).denominator()==1 for i in range(r)) and qval(C,x)==0:
            hs.append(x)
    print('nonzero order<=2 isotropic count',len(hs))
    results=[]
    for hi,h in enumerate(hs):
        H=subgroup([h],C)
        if len(H)!=2: continue
        Hperp=orth_complement(A,C,H)
        if len(Hperp)!=4*2: # |A_R|/|H| = 32/2=16
            pass
        reps=[]; used=set()
        for x in Hperp:
            if x in used: continue
            reps.append(x)
            for hh in H: used.add(add_mod1(x,hh))
        qs=Counter(qval(C,x) for x in reps)
        # q distribution in Q/Z; Delta3^1 {0^3,1/4^3,1/2,3/4}; Delta3^2 {0^3,1/4,1/2,3/4^3}
        dist=tuple(sorted((str(k),v) for k,v in qs.items()))
        isD1 = qs==Counter({QQ(0):3,QQ(1)/4:3,QQ(1)/2:1,QQ(3)/4:1})
        isD2 = qs==Counter({QQ(0):3,QQ(1)/4:1,QQ(1)/2:1,QQ(3)/4:3})
        # stabilizer
        stab=[]
        for p in perms:
            P=perm_to_matrix(p)
            HP={vec_mod1(vector(QQ,list(x))*P) for x in H}
            if HP==H: stab.append(p)
        # action on A_L
        def coset_index(x):
            for i,rep in enumerate(reps):
                if add_mod1(x,neg_mod1(rep)) in H: return i
            raise RuntimeError
        acts=[]
        for p in stab:
            P=perm_to_matrix(p)
            perm=[]
            for x in reps:
                y=vec_mod1(vector(QQ,list(x))*P)
                perm.append(coset_index(y))
            acts.append(perm)
        nontriv=any(perm!=list(range(8)) for perm in acts)
        # build L gram and roots
        G=make_L_gram(C,h)
        roots=len(QuadraticForm(ZZ,G).short_vector_list_up_to_length(2)[1])
        # order of h
        ordh=None
        for k in range(1,20):
            if all((k*xv[i]).denominator()==1 for i in range(r)):
                ordh=k; break
        results.append((hi,ordh,isD1,isD2,tuple(dist),len(stab),nontriv,roots))
        print(f'h{hi} ord{ordh} D1={isD1} D2={isD2} stab={len(stab)} nontriv={nontriv} roots={roots} h={tuple(str(x) for x in h)}')
    return C,A,perms,results

# Rank 17 candidates
analyze_R('D10+A1+D6',['D10','A1','D6'])
analyze_R('E7+A1+A1+D8',['E7','A1','A1','D8'])
# sanity rank15 class4 R=D8+A1+D6 with target Delta3^2
analyze_R('D8+A1+D6',['D8','A1','D6'])
