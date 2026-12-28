from math import gcd, isqrt
from rank2_lib import mmul, transpose, det2

def floor_sqrt_plus(D,b,m):
    # floor((sqrt(D)+b)/m), m>0, D>0 nonsquare
    k=isqrt(D)
    q=(k+b)//m
    # adjust: need q <= (sqrtD+b)/m < q+1
    # q is approx; check lower: qm - b <= sqrtD
    def le_sqrt(t):
        if t<=0: return True
        return t*t < D  # strict since irrational
    while not le_sqrt(q*m - b): q-=1
    while le_sqrt((q+1)*m - b): q+=1
    return q

def is_reduced_inf(a,b,c,D):
    if b>0 and a*c<0 and (a-c)*(a-c)<D: return True
    if a==0 and -b < 2*c <= b: return True
    if c==0 and -b < 2*a <= b: return True
    return False

def rho_with_matrix(a,b,c):
    D=b*b-4*a*c
    # returns new form, T=((0,-1),(1,s)) or etc
    if c!=0:
        cabs=abs(c); sign=1 if c>0 else -1
        if cabs*cabs >= D:
            s=sign*((cabs+b)//(2*cabs))
        else:
            s=sign*floor_sqrt_plus(D,b,2*cabs)
        Q=(c, -b+2*s*c, a - b*s + c*s*s)
        T=((0,-1),(1,s))
        return Q,T
    else:
        if b<0:
            return (a,-b,c), ((1,0),(0,-1))
        else:
            # Sage quo_rem trunc toward zero; b>0 so floor division
            q,r=divmod(a,b)
            if 2*r > b:
                q2,r2=divmod(a,-b)  # check Sage semantics; use floor? implement manually
                # In Sage quo_rem(-b): truncated toward zero? For now assume Python // with positive? -b negative; implement trunc
                q2=int(a/(-b)) if False else None
                # safer: Sage quo_rem with positive b and adjust: q_neg = -((a)//b) if a%b==0 else -((a)//b) ??? just use standard formula
                # For a=qb+r with 0<=r<b: a = (-q-1)(-b) + (b-r) if r>0; if r=0 q_neg=-q,r=0.
                if r==0: q2=-q; r2=0
                else: q2=-q-1; r2=b-r
                if 2*r2 > b:
                    pass
                q,r=q2,r2
            T=((1,0),(-q,1))
            return (r,b,c), T

def reduce_indef(a,b,c):
    # returns reduced (a,b,c), U matrix tuple (as in Sage U such that f*U=red)
    U=((1,0),(0,1))
    while not is_reduced_inf(a,b,c,b*b-4*a*c):
        (a,b,c),T=rho_with_matrix(a,b,c)
        U=mmul(U,T)
    return (a,b,c), U

def mat_inv2(M):
    d=det2(M)
    assert d in (1,-1)
    # inverse
    return ((d*M[1][1], -d*M[0][1]),(-d*M[1][0], d*M[0][0]))

def mat_vec_action_convention(f,M):
    # Sage f*M = f(M v): compute form coeffs of f(M(x,y))
    # M=((p,q),(r,s)) acts on column (x,y) -> (p x+q y, r x+s y)
    a,b,c=f
    p,q=M[0]; r,s=M[1]
    # f(px+qy, rx+sy)
    A=a*p*p + b*p*r + c*r*r
    B=2*a*p*q + b*(p*s+q*r) + 2*c*r*s
    C=a*q*q + b*q*s + c*s*s
    return (A,B,C)

def isometry_group_generators_primitive(f0):
    """f0 primitive tuple (a,b,c), D=b^2-4ac>0. Returns (Mplus or None, [detminus]) with M matrices tuples."""
    a,b,c=f0
    D=b*b-4*a*c
    assert D>0
    # square discriminant case
    d=isqrt(D)
    if d*d==D:
        # split: SO=+-I; test swap of isotropic lines
        def prim(x,y):
            g=gcd(abs(x),abs(y))
            return (x//g,y//g)
        if a!=0:
            x1=(-b+d); y1=2*a
            x2=(-b-d); y2=2*a
        else:
            x1,y1=1,0
            x2,y2=c,-b
        v1=prim(x1,y1); v2=prim(x2,y2)
        detv=v1[0]*v2[1]-v1[1]*v2[0]
        if detv==0: return None, []
        Vinv=((v2[1]//detv if False else None),)
        # compute rational M = V' V^-1 for sign choices, check integral
        detmins=[]
        from fractions import Fraction
        detv=Fraction(detv)
        # V columns v1,v2; V^-1 = 1/det [[v2y,-v2x],[-v1y,v1x]]
        Vinv=((Fraction(v2[1],detv),Fraction(-v2[0],detv)),(Fraction(-v1[1],detv),Fraction(v1[0],detv)))
        for s1 in (1,-1):
            for s2 in (1,-1):
                Vp=((s1*v2[0], s2*v1[0]),(s1*v2[1], s2*v1[1]))
                M=((Vp[0][0]*Vinv[0][0]+Vp[0][1]*Vinv[1][0], Vp[0][0]*Vinv[0][1]+Vp[0][1]*Vinv[1][1]),
                   (Vp[1][0]*Vinv[0][0]+Vp[1][1]*Vinv[1][0], Vp[1][0]*Vinv[0][1]+Vp[1][1]*Vinv[1][1]))
                if all(x.denominator==1 for row in M for x in row):
                    Mi=tuple(tuple(int(x) for x in row) for row in M)
                    if det2(Mi) in (1,-1) and mat_vec_action_convention(f0,Mi)==f0 and det2(Mi)==-1:
                        detmins.append(Mi); break
            if detmins: break
        return None, detmins
    # nonsquare D
    r,U=reduce_indef(a,b,c)
    # build cycle
    cycle=[]; mats=[]; cur=r; seen={}
    idx=0
    while cur not in seen:
        seen[cur]=idx; cycle.append(cur)
        nxt,T=rho_with_matrix(*cur)
        mats.append(T); cur=nxt; idx+=1
        if idx>100000: raise RuntimeError('cycle too long')
    if cur!=r: raise RuntimeError('cycle not return')
    P=((1,0),(0,1))
    for T in mats: P=mmul(P,T)
    M=mmul(mmul(U,P),mat_inv2(U))
    assert mat_vec_action_convention(f0,M)==f0, ('M not auto',f0,M,mat_vec_action_convention(f0,M))
    assert det2(M)==1
    fop=(a,-b,c)
    # reduce opposite: need transformation Uop with fop*Uop=rop
    rop,Uop=reduce_indef(*fop)
    detmins=[]
    if rop in seen:
        j=seen[rop]
        Q=((1,0),(0,1))
        for i in range(j): Q=mmul(Q,mats[i])
        # check r*Q=rop
        assert mat_vec_action_convention(r,Q)==rop
        # Pdet = Uop * (U*Q)^-1 with fop*Pdet=f
        UQ=mmul(U,Q)
        Pdet=mmul(Uop,mat_inv2(UQ))
        assert mat_vec_action_convention(fop,Pdet)==f0
        S=((1,0),(0,-1))
        Mdet=mmul(S,Pdet)
        assert det2(Mdet)==-1 and mat_vec_action_convention(f0,Mdet)==f0
        detmins=[Mdet]
    return M,detmins

def gens_for_form(f):
    """f=(a,b,c) arbitrary integral indefinite form. Returns generators list of matrices (not including split SO? always includes -I separately? return full list incl -I)"""
    a,b,c=f
    g=gcd(gcd(abs(a),abs(b)),abs(c))
    f0=(a//g,b//g,c//g)
    Mplus,dm=isometry_group_generators_primitive(f0)
    gens=[((-1,0),(0,-1))]
    if Mplus is not None: gens.append(Mplus)
    gens.extend(dm)
    return gens
