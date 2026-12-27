#!/usr/bin/env python3
"""
Exact verification for Q3: discriminant forms and Brown invariants of
Hermitian lattices over R = Z_2[i], plus Z/4 and small cases.

Arithmetic in K = Q(i) uses exact fractions.  To map a rational 2-adic
number mod Z_2 to the 2-primary part of Q/Z, only its denominator's
2-power matters: a/(2^n m), m odd, maps to a*m^{-1}/2^n (mod 1).
All quadratic-form values below are therefore exact Fractions.
Complex exponentials are only used at the final Brown-phase rounding.
"""
from fractions import Fraction as F
from collections import Counter
import cmath, math

# ---------- exact Q(i) arithmetic ----------
def C(a, b=0): return (F(a), F(b))
def cadd(x,y): return (x[0]+y[0], x[1]+y[1])
def csub(x,y): return (x[0]-y[0], x[1]-y[1])
def cmul(x,y): return (x[0]*y[0]-x[1]*y[1], x[0]*y[1]+x[1]*y[0])
def cscale(r,x): return (F(r)*x[0], F(r)*x[1])
def cconj(x): return (x[0], -x[1])
def cinv(x):
    d=x[0]*x[0]+x[1]*x[1]
    return (x[0]/d, -x[1]/d)

def mat_inv2(M):
    a,b=M[0]; c,d=M[1]
    det=csub(cmul(a,d),cmul(b,c)); di=cinv(det)
    return [[cmul(d,di), cmul((-b[0],-b[1]),di)],
            [cmul((-c[0],-c[1]),di), cmul(a,di)]]

def q_form(x,H):
    """h(x,x)=x^T H conj(x), linear in first variable."""
    n=len(x); xb=[cconj(z) for z in x]; s=C(0)
    for i in range(n):
        for j in range(n):
            s=cadd(s, cmul(cmul(x[i],H[i][j]), xb[j]))
    return s

def to_2primary(z):
    """For rational z in Q, return its class in Q_2/Z_2 as a Fraction mod 1."""
    num,den=z.numerator,z.denominator
    n=0
    while den%2==0:
        den//=2; n+=1
    if n==0: return F(0)
    mod=1<<n
    inv=pow(den % mod, -1, mod)
    return F((num*inv)%mod, mod)

def q_value(x,H):
    z=q_form(x,H)
    assert to_2primary(z[1])==0, ("non-real q", z)
    return to_2primary(z[0])

def brown_c(vals):
    """Brown c in Z/8 from exact Fraction values."""
    s=sum(cmath.exp(2j*math.pi*float(v)) for v in vals)
    mag=abs(s)/math.sqrt(len(vals))
    assert abs(mag-1)<1e-7, mag
    hits=[k for k in range(8)
          if abs(s/math.sqrt(len(vals))-cmath.exp(2j*math.pi*k/8))<1e-7]
    assert len(hits)==1, hits
    return hits[0]

# ---------- models for R/pi^m ----------
# pi=1+i; pi^{2s}~2^s and pi^{2s+1}~2^s*pi.
# R/pi^{2s} = (Z/2^s)^2; R/pi^{2s+1} has SNF (2^s,2^{s+1}),
# reps a in [0,2^s), b in [0,2^{s+1}).
def reps_pi(m):
    if m==0: return [(0,0)]
    if m%2==0:
        s=m//2
        return [(a,b) for a in range(1<<s) for b in range(1<<s)]
    s=(m-1)//2
    return [(a,b) for a in range(1<<s) for b in range(1<<(s+1))]

def order_mod_pi(z,m):
    for r in range((m+2)//2+2):
        mult=1<<r
        u,v=z[0]*mult,z[1]*mult
        if m%2==0:
            mod=1<<(m//2)
            if u%mod==0 and v%mod==0: return mult
        else:
            s=(m-1)//2; mod=1<<s
            if u%mod==0 and v%mod==0 and ((u//mod-v//mod)%2==0): return mult
    raise ValueError

pi=C(1,1); pibar=C(1,-1)

def block_values(kind,k,u=1):
    """Return list of (q, additive order) for a Hermitian block."""
    out=[]
    if kind=='rank1':
        # H=<2^k u>, trace dual = 1/(2^{k+1}u) R
        n=k+1; H=[[C((1<<k)*u)]]
        for z in reps_pi(2*n):
            x=[(F(z[0],(1<<n)*u), F(z[1],(1<<n)*u))]
            out.append((q_value(x,H), order_mod_pi(z,2*n)))
    elif kind=='hyper':
        # H=2^k [[0,1],[1,0]], trace dual = 1/2^{k+1} R^2
        n=k+1; a=1<<k
        H=[[C(0),C(a)],[C(a),C(0)]]
        reps=reps_pi(2*n); den=1<<n
        for z1 in reps:
            for z2 in reps:
                x=[C(F(z1[0],den),F(z1[1],den)),
                   C(F(z2[0],den),F(z2[1],den))]
                out.append((q_value(x,H),
                            max(order_mod_pi(z1,2*n),order_mod_pi(z2,2*n))))
    elif kind in ('pi0','pi1'):
        # 2^k [[2a,pi],[pibar,2a]], a=0 (pi0) or 1 (pi1)
        a=0 if kind=='pi0' else 1
        fac=1<<k
        H=[[C(2*a*fac),cscale(fac,pi)],
           [cscale(fac,pibar),C(2*a*fac)]]
        Ht=[[C(2*a),pi],[pibar,C(2*a)]]
        Hti=mat_inv2(Ht)
        m=2*k+3; den=1<<(k+1); reps=reps_pi(m)
        for z1 in reps:
            for z2 in reps:
                z=[C(z1[0],z1[1]), C(z2[0],z2[1])]
                y=[C(0),C(0)]
                for i in range(2):
                    for j in range(2):
                        y[i]=cadd(y[i],cmul(Hti[i][j],z[j]))
                x=[cscale(F(1,den),y[0]), cscale(F(1,den),y[1])]
                out.append((q_value(x,H),
                            max(order_mod_pi(z1,m),order_mod_pi(z2,m))))
    else:
        raise ValueError(kind)
    return out

# ---------- standard Wall blocks ----------
def wall_block(r,t=1,kind='C'):
    n=1<<r; out=[]
    if kind=='C':
        for x in range(n):
            q=F((t*x*x)%(2*n),2*n)
            o=1 if x==0 else n//math.gcd(x,n)
            out.append((q,o))
    elif kind=='E':
        for x in range(n):
            for y in range(n):
                q=F((x*y)%n,n)
                o=max(1 if x==0 else n//math.gcd(x,n),
                      1 if y==0 else n//math.gcd(y,n))
                out.append((q,o))
    elif kind=='F':
        for x in range(n):
            for y in range(n):
                q=F((x*x+x*y+y*y)%n,n)
                o=max(1 if x==0 else n//math.gcd(x,n),
                      1 if y==0 else n//math.gcd(y,n))
                out.append((q,o))
    return out

def direct_sum(*forms):
    out=[(F(0),1)]
    for f in forms:
        out=[((q1+q2)%1,max(o1,o2)) for q1,o1 in out for q2,o2 in f]
    return out

def summary(form):
    return dict(sorted(Counter(form).items()))

def report(name,vals):
    print(f"{name:24s} |A|={len(vals):6d} c={brown_c([q for q,_ in vals])}")

if __name__=='__main__':
    print("== Hermitian blocks over Z_2[i] ==")
    for k in range(3):
      report(f"<2^{k}>", block_values('rank1',k,1))
      report(f"<3*2^{k}>", block_values('rank1',k,3))
      report(f"2^{k} H_hyp", block_values('hyper',k))
      report(f"2^{k} H_odd0", block_values('pi0',k))
      report(f"2^{k} H_odd1", block_values('pi1',k))
    print("\n== Odd blocks are E/F pairs ==")
    for k in range(3):
      n=k+1
      assert summary(block_values('pi0',k)) == summary(direct_sum(wall_block(n+1,kind='E'),wall_block(n,kind='E')))
      assert summary(block_values('pi1',k)) == summary(direct_sum(wall_block(n+1,kind='F'),wall_block(n,kind='F')))
      print(f"k={k}: H_odd0 = E_{n+1} + E_{n} ; H_odd1 = F_{n+1} + F_{n} : OK")

    print("\n== Requested small finite forms: Brown c ==")
    tests={
      'C_1(1)':wall_block(1,1,'C'), 'C_1(3)':wall_block(1,3,'C'),
      'C_2(3)':wall_block(2,3,'C'), 'E_1':wall_block(1,1,'E'),
      'F_1':wall_block(1,1,'F'), 'C_1(1)^2':direct_sum(wall_block(1,1,'C'),wall_block(1,1,'C')),
      'C_1(3)^2':direct_sum(wall_block(1,3,'C'),wall_block(1,3,'C')),
      'E_1^2':direct_sum(wall_block(1,1,'E'),wall_block(1,1,'E')),
      'F_2+F_1':direct_sum(wall_block(2,1,'F'),wall_block(1,1,'F')),
    }
    for name,f in tests.items(): report(name,f)

    # anisotropic (Z/3)^2: q=(x^2+y^2)/3
    aniso=[]
    for x in range(3):
      for y in range(3):
        aniso.append((F((x*x+y*y)%3,3),1))
    report('aniso (Z/3)^2',aniso)
    # order-12 form: (1/4,1/4,2/3)
    ord12=[]
    for x in range(2):
      for y in range(2):
        for z in range(3):
          ord12.append(((F(x*x+y*y,4)+F(2*z*z,3))%1,1))
    report('order-12',ord12)

    # literal h-dual H=[2] has polar zero (compute directly)
    print("\n== Literal h-dual example H=[2] ==")
    # A=L#/L=(1/2 R)/R, reps R/2R; q=(z\bar z)/2 mod Z_2
    H2=[[C(2)]]
    vals=[]; polar_nonzero=False
    reps=[(a,b) for a in range(2) for b in range(2)]
    qs={}
    for a,b in reps:
        x=[C(F(a,2),F(b,2))]
        qs[(a,b)]=q_value(x,H2); vals.append(qs[(a,b)])
    print("q values on R/2R:",qs)
    for u in reps:
      for v in reps:
        uv=((u[0]+v[0])%2,(u[1]+v[1])%2)
        b=(qs[uv]-qs[u]-qs[v])%1
        if b!=0: polar_nonzero=True
    print("polar identically zero:",not polar_nonzero,"; Gauss sum:",abs(sum(cmath.exp(2j*math.pi*float(q)) for q in vals)))

    # Z/4 enhanced example Q(x)=3x^2 mod8 on Z/4 -> C_2(3)
    print("\n== Z/4 enhanced rank one ==")
    print("Q(x)=3x^2 mod 8, x in Z/4 -> q values",
          [F((3*x*x)%8,8) for x in range(4)],
          "c=",brown_c([F((3*x*x)%8,8) for x in range(4)]))
