from fractions import Fraction
from math import gcd, isqrt

def isqrt_safe(n):
    r=isqrt(n)
    assert r*r==n
    return r

def pell_unit(d):
    """fundamental solution (s,u) of s^2 - d u^2 = 1, d>0 nonsquare"""
    a0=isqrt(d)
    if a0*a0==d: return None
    p2,p1=0,1
    q2,q1=1,0
    m,k,a=0,1,a0
    while True:
        p=a*p1+p2
        q=a*q1+q2
        if p*p-d*q*q==1:
            return (p,q)
        p2,p1=p1,p
        q2,q1=q1,q
        m=k*a-m
        k=(d-m*m)//k
        a=(a0+m)//k

def snf2(G):
    # G tuple ((g00,g01),(g10,g11)) integers, symmetric
    # returns d1,d2,U,V as tuples such that U G V = diag(d1,d2)
    # use Sage via subprocess? Better implement 2x2 Smith/Hermite.
    raise NotImplementedError

def mat2_mul(A,B):
    return ((A[0][0]*B[0][0]+A[0][1]*B[1][0], A[0][0]*B[0][1]+A[0][1]*B[1][1]),
            (A[1][0]*B[0][0]+A[1][1]*B[1][0], A[1][0]*B[0][1]+A[1][1]*B[1][1]))

def transpose(A):
    return ((A[0][0],A[1][0]),(A[0][1],A[1][1]))

def mmul(A,B):
    return ((A[0][0]*B[0][0]+A[0][1]*B[1][0], A[0][0]*B[0][1]+A[0][1]*B[1][1]),
            (A[1][0]*B[0][0]+A[1][1]*B[1][0], A[1][0]*B[0][1]+A[1][1]*B[1][1]))

def det2(A): return A[0][0]*A[1][1]-A[0][1]*A[1][0]

def sgn(x): return (x>0)-(x<0)

def det_minus_isometries(H):
    """Return list of det -1 isometries M of primitive symmetric H (tuple tuples), assuming M^2=I"""
    A,B=H[0]; _,C=H[1]
    sols=[]
    if B==0:
        sols.append(((1,0),(0,-1)))
        sols.append(((-1,0),(0,1)))
    elif A==C:
        sols.append(((0,1),(1,0)))
        sols.append(((0,-1),(-1,0)))
    else:
        g=gcd(abs(A-C),abs(2*B))
        p=(A-C)//g
        q=(2*B)//g
        for m in (1,-1):
            alpha=p*m; beta=q*m
            if beta==0: continue
            num=1-alpha*alpha
            if num % beta !=0: continue
            gamma=num//beta
            M=((alpha,beta),(gamma,-alpha))
            if mmul(transpose(M),mmul(H,M))==H:
                sols.append(M)
    # dedupe
    out=[]
    for M in sols:
        if M not in out: out.append(M)
    return out

def gens_O(H):
    """Generators of O(H) for primitive integral symmetric H with det<0. Returns list of matrices."""
    A,B=H[0]; _,C=H[1]
    delta=B*B-A*C
    assert delta>0
    gens=[((-1,0),(0,-1))]
    if isqrt(delta)**2 != delta:
        s,u=pell_unit(delta)
        M=((s-B*u, -C*u),(A*u, s+B*u))
        assert mmul(transpose(M),mmul(H,M))==H
        gens.append(M)
    else:
        # split: SO(H) = {+-I}? check: solutions s^2-delta u^2=1 with delta square -> u=0
        pass
    # add one det -1 isometry if exists
    dm=det_minus_isometries(H)
    if dm:
        gens.append(dm[0])
    return gens

# ----- A_L computation with exact integer SNF via sympy-free 2x2 algorithm -----
def smith2(G):
    M=[[int(G[0][0]),int(G[0][1])],[int(G[1][0]),int(G[1][1])]]
    U=[[1,0],[0,1]]
    V=[[1,0],[0,1]]
    def matmul(A,B):
        return [[A[0][0]*B[0][0]+A[0][1]*B[1][0], A[0][0]*B[0][1]+A[0][1]*B[1][1]],
                [A[1][0]*B[0][0]+A[1][1]*B[1][0], A[1][0]*B[0][1]+A[1][1]*B[1][1]]]
    def row_add(i,j,c): # row i += c*row j
        for k in range(2): M[i][k]+=c*M[j][k]
        for k in range(2): U[i][k]+=c*U[j][k]
    def row_swap(i,j):
        M[i],M[j]=M[j],M[i]; U[i],U[j]=U[j],U[i]
    def row_neg(i):
        M[i]=[-x for x in M[i]]; U[i]=[-x for x in U[i]]
    def col_add(j,i,c): # col j += c*col i
        for k in range(2): M[k][j]+=c*M[k][i]
        for k in range(2): V[k][j]+=c*V[k][i]
    def col_swap(i,j):
        for k in range(2): M[k][i],M[k][j]=M[k][j],M[k][i]
        for k in range(2): V[k][i],V[k][j]=V[k][j],V[k][i]
    def col_neg(i):
        for k in range(2): M[k][i]=-M[k][i]; V[k][i]=-V[k][i]
    while True:
        if M[0][0]==0 and M[0][1]==0 and M[1][0]==0 and M[1][1]==0:
            break
        if M[0][0]==0:
            if M[0][1]!=0: col_swap(0,1)
            elif M[1][0]!=0: row_swap(0,1)
            else: row_swap(0,1); col_swap(0,1)
        # reduce (0,1)
        if M[0][1]!=0:
            q=M[0][1]//M[0][0]
            col_add(1,0,-q)
            if M[0][1]!=0:
                col_swap(0,1)
            continue
        if M[1][0]!=0:
            q=M[1][0]//M[0][0]
            row_add(1,0,-q)
            if M[1][0]!=0:
                row_swap(0,1)
            continue
        # diagonal now
        if M[0][0]<0: row_neg(0)
        if M[1][1]<0: row_neg(1)
        if M[1][1] % M[0][0] != 0:
            row_add(0,1,1)
            continue
        break
    if M[0][0]<0: row_neg(0)
    if M[1][1]<0: row_neg(1)
    # ensure d1 | d2 (already) and positive
    return M,U,V

def build_A(G):
    Sm,U,V=smith2(G)
    d1,d2=Sm[0][0],Sm[1][1]
    # verify U G V = diag
    H=mmul(U,mmul(G,V))
    assert H==((d1,0),(0,d2)), (H,d1,d2)
    qs={}
    for m1 in range(d1):
        for m2 in range(d2):
            x0=Fraction(V[0][0]*m1,d1)+Fraction(V[0][1]*m2,d2)
            x1=Fraction(V[1][0]*m1,d1)+Fraction(V[1][1]*m2,d2)
            q=Fraction(1,2)*(G[0][0]*x0*x0+2*G[0][1]*x0*x1+G[1][1]*x1*x1)
            q=q-(q.numerator//q.denominator)
            qs[(m1,m2)]=q
    return d1,d2,U,V,qs

def action_tuple(M,G,d1,d2,U,V):
    cols=[]
    for (m1,m2) in [(1 % d1,0),(0,1 % d2)]:
        x0=Fraction(V[0][0]*m1,d1)+Fraction(V[0][1]*m2,d2)
        x1=Fraction(V[1][0]*m1,d1)+Fraction(V[1][1]*m2,d2)
        y0=M[0][0]*x0+M[0][1]*x1
        y1=M[1][0]*x0+M[1][1]*x1
        n0=G[0][0]*y0+G[0][1]*y1
        n1=G[1][0]*y0+G[1][1]*y1
        assert n0.denominator==1 and n1.denominator==1
        n0=int(n0); n1=int(n1)
        p0=U[0][0]*n0+U[0][1]*n1
        p1=U[1][0]*n0+U[1][1]*n1
        cols.append((p0 % d1,p1 % d2))
    (p,r),(q,s)=cols
    return (p%d1,q%d1,r%d2,s%d2)

def apply_tuple(t,m1,m2,d1,d2):
    p,q,r,s=t
    return ((p*m1+q*m2)%d1,(r*m1+s*m2)%d2)

def compose(t1,t2,d1,d2):
    p,q,r,s=t1; P,Q,R,S=t2
    return ((p*P+q*R)%d1,(p*Q+q*S)%d1,(r*P+s*R)%d2,(r*Q+s*S)%d2)

def subgroup(gens,d1,d2):
    ident=(1%d1,0,0,1%d2)
    seen={ident}; frontier=[ident]
    gens=list(set(gens))
    while frontier:
        new=[]
        for t in frontier:
            for g in gens:
                u=compose(g,t,d1,d2)
                if u not in seen:
                    seen.add(u); new.append(u)
        frontier=new
    return seen

def aut_q(d1,d2,qs):
    elements=[(m1,m2) for m1 in range(d1) for m2 in range(d2)]
    qvals=qs
    autos=[]
    y1s=[(a,b) for a in range(d1) for b in range(d2) if (d1*a)%d1==0 and (d1*b)%d2==0]
    y2s=elements
    for y1 in y1s:
        for y2 in y2s:
            ok=True; img=set()
            for (m1,m2) in elements:
                x=((y1[0]*m1+y2[0]*m2)%d1,(y1[1]*m1+y2[1]*m2)%d2)
                if qvals[x]!=qvals[(m1,m2)]:
                    ok=False; break
                img.add(x)
            if ok and len(img)==d1*d2:
                autos.append((y1[0],y2[0],y1[1],y2[1]))
    return autos

def analyze_form(f):
    """f=(a,b,c) integral binary quadratic form with discriminant D>0. Returns dict."""
    a,b,c=f
    D=b*b-4*a*c
    G=((2*a,b),(b,2*c))
    lam=abs(gcd(gcd(abs(G[0][0]),abs(G[0][1])),gcd(abs(G[1][0]),abs(G[1][1]))))
    H=((G[0][0]//lam,G[0][1]//lam),(G[1][0]//lam,G[1][1]//lam))
    delta=H[0][1]**2-H[0][0]*H[1][1]
    assert delta>0
    gensH=gens_O(H)
    d1,d2,U,V,qs=build_A(G)
    Q=aut_q(d1,d2,qs)
    gensA=[action_tuple(M,G,d1,d2,U,V) for M in gensH]
    # verify generators are in Q
    for t in gensA: assert t in Q, (f,t,Q)
    img=subgroup(gensA,d1,d2)
    return {'f':f,'D':D,'lam':lam,'H':H,'delta':delta,'d1':d1,'d2':d2,
            'Qsize':len(Q),'imgsize':len(img),'surj':len(img)==len(Q),
            'gensH':gensH,'Q':Q,'img':img}
