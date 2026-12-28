"""Convert MG to primary-power cyclic decomposition (CRT idempotent basis)."""
import sys
sys.path.insert(0,'scripts')
from math import gcd
from fractions import Fraction
from metric import MG, canonicalize

def factorize(n):
    fac=[]; d=2
    while d*d<=n:
        if n%d==0:
            e=0
            while n%d==0: n//=d; e+=1
            fac.append((d,e))
        d += 1 if d==2 else 2
    if n>1: fac.append((n,1))
    return fac

def to_primary(g):
    """Return isometric MG with each modulus a prime power."""
    mods=[]; coords=[]  # coords: vector in old MG
    for i,n in enumerate(g.mods):
        for p,e in factorize(n):
            m=p**e
            # idempotent in Z/n: e_i = (n//m) * inv(n//m mod m) mod n
            q=n//m
            inv=pow(q % m, -1, m)
            idem=(q*inv) % n
            mods.append(m)
            v=[0]*g.r; v[i]=idem
            coords.append(tuple(v))
    def apply(v,x):
        # sum x_t * v_t in old group
        res=[0]*g.r
        for t,xt in enumerate(x):
            if xt:
                for k in range(g.r):
                    res[k]+=xt*coords[t][k]
        return tuple(res[k] % g.mods[k] for k in range(g.r))
    zero=tuple(0 for _ in range(g.r))
    a=[]
    for t,m in enumerate(mods):
        v=apply(coords,[1 if s==t else 0 for s in range(len(mods))])
        qv=g.q(v) if g.r>0 else Fraction(0)
        av=qv*m*m
        assert av.denominator==1, (g.mods,mods,t,qv)
        a.append(int(av)%(m*m))
    c={}
    for i in range(len(mods)):
        for j in range(i+1,len(mods)):
            vi=apply(coords,[1 if s==i else 0 for s in range(len(mods))])
            vj=apply(coords,[1 if s==j else 0 for s in range(len(mods))])
            bv=(g.q(tuple((vi[k]+vj[k])%g.mods[k] for k in range(g.r))) - g.q(vi) - g.q(vj)) % 1 if g.r>0 else Fraction(0)
            gg=gcd(mods[i],mods[j])
            cv=bv*gg
            assert cv.denominator==1
            c[(i,j)]=int(cv)%gg
    return canonicalize(MG(tuple(mods), tuple(a), c))
