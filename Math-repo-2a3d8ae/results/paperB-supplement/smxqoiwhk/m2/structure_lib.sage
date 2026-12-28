from sage.all import *
import json, random
from collections import Counter, deque

def root_simple_data(G):
    """Return (roots, simple, C, B) where simple rows in L-basis coords, C Gram, B matrix rows=simple roots."""
    Q=QuadraticForm(ZZ,G)
    roots=[tuple(r) for r in Q.short_vector_list_up_to_length(2)[1]]
    S=set(roots)
    n=G.nrows()
    rng=random.Random(int(987654321))
    while True:
        v=[rng.randint(-1000,1000) for _ in range(n)]
        vals=[sum(a[i]*v[i] for i in range(n)) for a in roots]
        if all(x!=0 for x in vals): break
    pos=[a for a,x in zip(roots,vals) if x>0]
    posset=set(pos)
    simple=[]
    for a in pos:
        is_sum=False
        for b in pos:
            c=tuple(a[i]-b[i] for i in range(n))
            if c in posset:
                is_sum=True; break
        if not is_sum: simple.append(a)
    B=matrix(ZZ, simple)  # rows simple roots in L-basis ambient coords
    C=B*G*B.transpose()
    return roots, simple, C, B

def ade_type_from_cartan(C):
    """Identify connected ADE component by rank and det, return (type, rank); C is Cartan of connected component."""
    r=C.nrows(); d=int(C.det())
    if r==1 and d==2: return ('A1',1)
    if d==r+1 and r>=1: return ('A%d'%r, r)
    if d==4 and r>=4: return ('D%d'%r, r)
    if r==4 and d==4: return ('D4',4)  # covered by above
    if r==6 and d==3: return ('E6',6)
    if r==7 and d==2: return ('E7',7)
    if r==8 and d==1: return ('E8',8)
    return ('UNKNOWN(r=%d,det=%d)'%(r,d), r)

def components_of_C(C):
    r=C.nrows()
    # graph edges where C[i,j]!=0
    adj=[[] for _ in range(r)]
    for i in range(r):
        for j in range(r):
            if i!=j and C[i,j]!=0:
                adj[i].append(j)
    seen=[False]*r; comps=[]
    for i in range(r):
        if not seen[i]:
            stack=[i]; seen[i]=True; comp=[]
            while stack:
                u=stack.pop(); comp.append(u)
                for v in adj[u]:
                    if not seen[v]:
                        seen[v]=True; stack.append(v)
            comps.append(sorted(comp))
    return comps

def graph_automorphisms(C):
    """Return list of permutations preserving C as permutation matrices P (P C P^T = C)."""
    r=C.nrows()
    if r==0: return [(),]
    Gp=Graph([range(r), lambda i,j: i!=j and C[i,j]!=0])
    aut=Gp.automorphism_group()
    perms=[]
    for g in aut:
        # g acts on vertices: i -> g(i)
        p=tuple(int(g(i)) for i in range(r))
        # permutation matrix P with P[i,p[i]]=1
        P=matrix(ZZ,r,r,lambda i,j: 1 if j==p[i] else 0)
        if P*C*P.transpose()==C:
            perms.append(p)
    return perms

def perm_to_matrix(p):
    r=len(p)
    return matrix(ZZ,r,r,lambda i,j: 1 if j==p[i] else 0)

# ---------- finite quadratic module A_R = Q^r / Z^r with Gram C ----------
def frac(x):
    from fractions import Fraction
    return x - int(x//1)

def vec_mod1(v):
    return tuple(v[i]-v[i].floor() for i in range(len(v)))

def add_mod1(a,b):
    return tuple(a[i]+b[i]- (a[i]+b[i]).floor() for i in range(len(a)))

def neg_mod1(a):
    return tuple((-a[i])+((-a[i]).floor()) for i in range(len(a)))

def discr_elements(C):
    """Enumerate A_R = Q^r/Z^r with bilinear b(x,y)=x C y^T mod 1.
    Use Smith normal form of C to parametrize x = k * C^{-1}? Elements are x in Q^r/Z^r; 
    Easier: A_R = Z^r C^{-1} / Z^r? Actually x in Q^r/Z^r with x C integral.
    Use dual basis: x = z C^{-1} for z in Z^r column/row; mod Z^r. Enumerate z mod C Z^r via SNF."""
    r=C.nrows()
    # Smith normal form: U C V = D (Sage: C.smith_form gives D,U,V with U*C*V=D)
    D,U,V = C.smith_form()
    # invariant factors d_i = D[i,i]; x = (z * V^{-1}? ) Let's derive: x C in Z^r => x = z C^{-1} for z in Z^r.
    # x mod Z^r. z ~ z + w C for w in Z^r. The quotient Z^r / C Z^r (rows: z ~ z + w C).
    # C = U^{-1} D V^{-1}; enumerating quotient can use SNF. But sizes tiny; simpler brute force using denominators D0=det C:
    # Any x in A_R has coordinates in (1/det)Z? For integral C, x C in Z^r => x = z C^{-1}, entries in (1/det)Z.
    det=int(C.det())
    invC=C.inverse()
    # enumerate z in (Z/det? no) Let's just enumerate x in (1/det Z / Z)^r satisfying x C integral and |A_R|=det.
    # Number candidates det^r too many for r=14. Use SNF properly.
    # z ∈ Z^r; z ~ z + w C. Smith U C V = D => C = U^{-1} D V^{-1}; C Z^r? For row z, z ~ z + w C = z + w U^{-1} D V^{-1}.
    # Let z' = z V? Hmm. Easier: use Sage TorsionQuadraticModule via IntegralLattice(C).discriminant_group() and list elements/lifts.
    L=IntegralLattice(C)
    Dm=L.discriminant_group()
    elems=[]
    for x in Dm:
        v=vector(QQ,x.lift())
        # lift in ambient coords is in dual of Z^r with Gram C, i.e., coordinates x in Q^r (since L is Z^r)
        elems.append(vec_mod1(v))
    return elems

def format_frac(t):
    return tuple(str(x) for x in t)

def bilin(C,x,y):
    # x,y rows Q^r; b=x C y^T mod 1
    return QQ(vector(QQ,list(x))*C*vector(QQ,list(y)))

def qval(C,x):
    q=bilin(C,x,x)/2
    return q-q.floor()

def subgroup(gens,C):
    r=C.nrows()
    zero=tuple(QQ(0) for _ in range(r))
    H={zero}
    changed=True
    while changed:
        changed=False
        for a in list(H):
            for g in gens:
                b=add_mod1(a,g)
                if b not in H:
                    H.add(b); changed=True
    return H

def orth_complement(A,C,H):
    return [x for x in A if all(bilin(C,x,h) in ZZ for h in H)]

def is_iso_Delta3sq(C, reps):
    # reps are elements of A_L = Hperp/H; compute q values
    qs=[]
    for x in reps:
        qs.append(qval(C,x))
    cnt=Counter([q for q in qs])
    return cnt==Counter({QQ(0):3, QQ(1)/4:1, QQ(1)/2:1, QQ(3)/4:3})

def analyze_class(G):
    roots, simple, C, B = root_simple_data(G)
    comps=components_of_C(C)
    types=[]
    for comp in comps:
        Csub=C.matrix_from_rows_and_columns(comp,comp)
        types.append(ade_type_from_cartan(Csub))
    r=len(simple)
    rankL=G.nrows()
    info={'nroots':len(roots),'rankR':r,'rankL':rankL,'types':types,'C':C,'B':B}
    if r<rankL:
        return info
    # H = span classes of rows of B^{-1} mod 1
    Binv=B.inverse()
    A=discr_elements(C)
    Aset=set(A)
    gens=[]
    for i in range(rankL):
        v=vector(QQ,list(Binv.row(i)))  # row i of B^{-1}: e_i = v * B
        c=vec_mod1(v)
        assert c in Aset, (c, len(Aset))
        gens.append(c)
    H=subgroup(gens,C)
    info['H_order']=len(H); info['A_R_order']=len(A)
    Hperp=orth_complement(A,C,H)
    assert len(Hperp)==8*len(H)
    # coset reps of H in Hperp
    reps=[]
    used=set()
    for x in Hperp:
        if x in used: continue
        reps.append(x)
        for h in H:
            used.add(add_mod1(x,h))
    info['AL_iso']=is_iso_Delta3sq(C,reps)
    # automorphism group of Dynkin graph
    perms=graph_automorphisms(C)
    # Out(R) count = len(perms) (automorphisms of C; W acts trivially on C? Wait diagram automorphisms are permutations preserving C)
    # stabilizer of H
    stab=[]
    for p in perms:
        P=perm_to_matrix(p)
        # action on A_R: x -> x P (row) mod 1? Check: φ(α_i)=α_{p(i)}: x=sum x_i α_i -> sum x_i α_{p(i)}; coord j = x_{p^{-1}(j)}. Row x * P where P[i,p(i)]=1 gives (xP)_j = x_{p^{-1}(j)}. yes.
        HP={vec_mod1(vector(QQ,list(x))*P) for x in H}
        if HP==H:
            stab.append(p)
    info['out_order']=len(perms); info['stab_order']=len(stab)
    # action of stab on A_L = Hperp/H
    def coset_index(x):
        for i,rep in enumerate(reps):
            if add_mod1(x,neg_mod1(rep)) in H:
                return i
        raise RuntimeError('not found')
    action_nonTrivial=False
    action_perms=[]
    for p in stab:
        P=perm_to_matrix(p)
        perm=[]
        for x in reps:
            y=vec_mod1(vector(QQ,list(x))*P)
            perm.append(coset_index(y))
        action_perms.append(perm)
        # identity perm? note q preserves may permute equal-q classes
        if perm!=list(range(len(reps))):
            action_nonTrivial=True
    info['action_nonTrivial']=action_nonTrivial
    info['stab']=stab
    info['action_perms']=action_perms
    info['reps']=reps
    info['H']=H
    return info
