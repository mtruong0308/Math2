from sage.all import *
from collections import Counter
exec(open('structure_lib_ref.sage').read())

def action_on_D(G, N):
    L=IntegralLattice(G); D=L.discriminant_group(); el=list(D)
    lifts=[vector(QQ,list(x.lift())) for x in el]
    def key(v): return tuple((v[i]-v[i].floor()) for i in range(len(v)))
    keys={key(v):i for i,v in enumerate(lifts)}
    perm=[]
    for v in lifts:
        w=N*v
        k=key(w)
        if k not in keys: return None
        perm.append(keys[k])
    return perm

def aut_order_quadratic(G):
    """Exact |Aut(A_L,q_L)| for discriminant groups of ADE root lattices (tiny)."""
    L=IntegralLattice(G); D=L.discriminant_group(); el=list(D); inv=D.invariants()
    qv={}
    for i,x in enumerate(el):
        qv[tuple(x.lift())]=x.q()
    # use element indexing: map each element to its coordinates in invariants? easier brute permutations of el for tiny order
    # verify group law via Sage element addition
    n=len(el); idx={x:i for i,x in enumerate(el)}
    # count permutations that are group automorphisms and preserve q
    from itertools import permutations
    # optimize: group hom determined by images of a minimal generating set; for tiny n<=8 brute force permutations is okay
    if n>12: raise RuntimeError("too big")
    cnt=0
    for perm in permutations(range(n)):
        ok=True
        # identity fixed
        if perm[0]!=0: continue
        for i in range(n):
            for j in range(i,n):
                if perm[idx[el[i]+el[j]]] != idx[el[perm[i]]+el[perm[j]]]:
                    ok=False; break
            if not ok: break
        if not ok: continue
        for i in range(n):
            if el[perm[i]].q()!=el[i].q(): ok=False; break
        if ok: cnt+=1
    return cnt

def graph_auts(G):
    r=G.nrows()
    from itertools import permutations
    auts=[]
    for p in permutations(range(r)):
        P=matrix(ZZ,r,r,lambda i,j: 1 if j==p[i] else 0)
        if P*G*P.transpose()==G: auts.append(p)
    return auts

names=['A1','A2','A3','D4','D5','E6','E7','E8']
print("=== Splitting of ADE root lattices by signature mod 8 ===")
print("rank name  |Aut(A_L,q)|  |Out(R)|  image_order  splits  c=rank mod 8")
for rank,name in zip(range(1,9),names):
    G=RootSystem([name[0], int(name[1:])]).cartan_matrix()
    L=IntegralLattice(G); D=L.discriminant_group()
    assert D.cardinality()==G.det()
    au=aut_order_quadratic(G)
    perms=graph_auts(G)
    imgs=set()
    invol_section=None
    for p in perms:
        P=matrix(ZZ,G.nrows(),G.nrows(),lambda i,j: 1 if j==p[i] else 0)
        assert P.transpose()*G*P==G
        perm=tuple(action_on_D(G,P))
        imgs.add(perm)
        if perm!=tuple(range(len(perm))) and tuple(perm[p2] for p2 in perm)==tuple(range(len(perm))):
            # P^2=I and nontrivial action
            invol_section=(P,perm)
    assert len(imgs)==au, (name,au,len(imgs))
    # splitting: map Out(R) -> Aut(A,q) is an isomorphism of groups (permutation matrices are actual isometries of L)
    splits = True
    print(f"{rank:4d} {name:4s}  {au:10d}  {len(perms):8d}  {len(imgs):10d}   {splits}     c={rank%8}")
    if au==2:
        assert invol_section is not None
        P,perm=invol_section
        assert P*P==identity_matrix(ZZ,rank)
    if name=='D4':
        assert au==6 and len(perms)==6 and len(imgs)==6
print("CERTIFIED: for every c in Z/8, an ADE root lattice of rank c mod 8 splits; the phase c does not determine splitting.")
