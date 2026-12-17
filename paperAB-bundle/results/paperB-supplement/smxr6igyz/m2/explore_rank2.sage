# Exploration of surjectivity for indefinite rank-2 even lattices
from fractions import Fraction
from math import gcd

def matmul2(A,B): return (A[0]*B[0]+A[1]*B[2], A[0]*B[1]+A[1]*B[3], A[2]*B[0]+A[3]*B[2], A[2]*B[1]+A[3]*B[3])

def snf_data(G):
    # G 2x2 integer Matrix
    S,U,V = G.smith_form()
    d1 = int(S[0,0]); d2=int(S[1,1])
    assert d1*d2 == abs(G.det())
    return d1,d2,U,V

def build_A(G):
    from fractions import Fraction
    d1,d2,U,V = snf_data(G)
    # x = V * (m1/d1, m2/d2)
    # q(m)=1/2 x^T G x mod 1
    # precompute G*V/d etc
    qs={}
    for m1 in range(d1):
        for m2 in range(d2):
            # x rational vector
            x0 = Fraction(int(V[0,0])*m1, d1) + Fraction(int(V[0,1])*m2, d2)
            x1 = Fraction(int(V[1,0])*m1, d1) + Fraction(int(V[1,1])*m2, d2)
            q = Fraction(1,2)*(G[0,0]*x0*x0 + 2*G[0,1]*x0*x1 + G[1,1]*x1*x1)
            q = q - (q.numerator // q.denominator)
            qs[(m1,m2)] = q
    return d1,d2,U,V,qs

def action_tuple(M,G,d1,d2,U,V):
    # M 2x2 integer tuple (a,b,c,d) acting on lattice column vectors
    # for each basis element e_j in A coords m, x=V*(m/d), y=M x, n=G y, m'=U n mod S
    cols=[]
    for (m1,m2) in [(1 % d1,0),(0,1 % d2)]:
        x0 = Fraction(int(V[0,0])*m1, d1) + Fraction(int(V[0,1])*m2, d2)
        x1 = Fraction(int(V[1,0])*m1, d1) + Fraction(int(V[1,1])*m2, d2)
        y0 = M[0]*x0 + M[1]*x1
        y1 = M[2]*x0 + M[3]*x1
        n0 = G[0,0]*y0 + G[0,1]*y1
        n1 = G[1,0]*y0 + G[1,1]*y1
        assert n0.denominator==1 and n1.denominator==1, (M,G,x0,x1,n0,n1)
        n0=int(n0); n1=int(n1)
        p0 = int(U[0,0])*n0 + int(U[0,1])*n1
        p1 = int(U[1,0])*n0 + int(U[1,1])*n1
        cols.append((p0 % d1, p1 % d2))
    (p,r),(q,s) = cols
    return (p % d1, q % d1, r % d2, s % d2)

def apply_tuple(t,m1,m2,d1,d2):
    p,q,r,s = t
    return ((p*m1 + q*m2) % d1, (r*m1 + s*m2) % d2)

def compose(t1,t2,d1,d2):
    # t1 o t2
    p,q,r,s=t1; P,Q,R,S=t2
    return ((p*P+q*R)%d1, (p*Q+q*S)%d1, (r*P+s*R)%d2, (r*Q+s*S)%d2)

def subgroup_size(gens,d1,d2):
    ident=(1 % d1,0,0,1 % d2)
    seen={ident}
    frontier=[ident]
    gens=list(set(gens))
    while frontier:
        new=[]
        for t in frontier:
            for g in gens:
                u=compose(g,t,d1,d2)
                if u not in seen:
                    seen.add(u); new.append(u)
        frontier=new
    return len(seen), seen

def aut_q(d1,d2,qs):
    # enumerate all homomorphisms images of e1,e2 then test q
    elements=[(m1,m2) for m1 in range(d1) for m2 in range(d2)]
    qvals={e:qs[e] for e in elements}
    autos=[]
    # image of e1=(1,0) must be killed by d1
    y1s=[(a,b) for a in range(d1) for b in range(d2) if (d1*a)%d1==0 and (d1*b)%d2==0]
    # d1*e1=0 -> d1*y1=0
    y2s=elements
    for y1 in y1s:
        for y2 in y2s:
            # check hom and q preservation on all elements
            ok=True
            img=set()
            for (m1,m2) in elements:
                x=( (y1[0]*m1 + y2[0]*m2) % d1, (y1[1]*m1 + y2[1]*m2) % d2 )
                if qvals[x] != qvals[(m1,m2)]:
                    ok=False; break
                img.add(x)
            if ok and len(img)==d1*d2:
                autos.append((y1[0], y2[0], y1[1], y2[1]))
    return autos

def psi(d):
    # nontrivial class in Q(sqrt d) fundamental, get solutions s^2 - d u^2 = 1
    # for d>0 nonsquare
    K = QuadraticField(d)
    # unit group gens values; find fundamental totally positive unit? 
    # Use continued fraction of sqrt(d) or PARI bnfunit
    # Sage: K.unit_group().gens_values() includes -1 and fundamental
    uv = K.unit_group().gens_values()
    # filter norm +1 and express a+b*sqrt(d)
    # K.gen() is w with w^2=d if d≡2,3 mod4 else (1+sqrt d)/2
    cands=[]
    for u in uv:
        if u.norm()==1:
            # coordinates in basis [1,w] where w=sqrt d? Use K.gen()
            w=K.gen()
            # u = a + b*w
            pol=u.polynomial()
            # polynomial in w: coeffs c0+c1*w
            c0=int(pol[0]); c1=int(pol[1])
            if w**2 == d: # d≡2,3 mod4, /4? actually K.gen()=sqrt d if d≡2,3 mod4
                pass
            else:
                # w=(1+sqrt d)/2 -> u=c0+c1(1+sqrt d)/2 = (2c0+c1 + c1 sqrt d)/2
                pass
            # Instead express in basis of ring: solve using K.coordinate_vector?
            # use u in terms of sqrt solve
            # Let's just directly compute using polynomial: w^2 = t*w + n? K.gen().minpoly()
            pass
    return None

def solve_pell_4(D):
    # solutions t^2 - D u^2 = 4 or +1 etc using QuadraticField and ring of integers
    # We need fundamental solution of s^2 - D u^2 = 1 for D>0 nonsquare (not necessarily field disc)
    # Use continued fraction via Sage continued_fraction(sqrt(D))
    from sage.all import continued_fraction
    cf = continued_fraction(sqrt(D))
    # find first convergent with p^2 - D q^2 = 1
    # period
    for i in range(1, 2000):
        p = cf.p(i)[0] if False else None
    # use standard implementation of CF of sqrt(D) with integers
    # periodic CF expansion of sqrt(D)
    a0=isqrt(D)
    if a0*a0==D: return None
    m=0; den=1; a=a0
    p_prev2,p_prev1 = 0,1
    q_prev2,q_prev1 = 1,0
    # convergent p_n/q_n
    for i in range(10000):
        # current a
        p_cur = a*p_prev1 + p_prev2
        q_cur = a*q_prev1 + q_prev2
        if p_cur*p_cur - D*q_cur*q_cur == 1:
            return (p_cur,q_cur)
        # update
        p_prev2,p_prev1 = p_prev1,p_cur
        q_prev2,q_prev1 = q_prev1,q_cur
        m = den*a - m
        den = (D - m*m)//den
        a = (a0 + m)//den
    return None
