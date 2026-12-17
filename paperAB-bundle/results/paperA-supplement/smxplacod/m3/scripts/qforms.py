from fractions import Fraction
from itertools import product
import cmath, math

def mod1(x):
    return x - math.floor(x)

def add_group(v, w, mods):
    return tuple((a+b) % m for a,b,m in zip(v,w,mods))

def elements(mods):
    if not mods:
        return [()]
    return list(product(*[range(m) for m in mods]))

def q_C(r, t):
    m = 2**r
    def q(v):
        x = v[0]
        return Fraction(t * (x % m)**2, 2**(r+1))
    return ([m], q)

def q_E(r):
    m = 2**r
    def q(v):
        x,y = v
        return Fraction(x*y, m)
    return ([m,m], q)

def q_F(r):
    m = 2**r
    def q(v):
        x,y = v
        return Fraction(x*x + x*y + y*y, m)
    return ([m,m], q)

def q_odd(p, k, a):
    m = p**k
    def q(v):
        x = v[0]
        return Fraction(a * (x % m)**2, m)
    return ([m], q)

def gauss_sum_exact_numeric(mods, q, prec=80):
    # use mpmath high precision
    import mpmath as mp
    mp.mp.dps = prec
    els = elements(mods)
    n = len(els)
    s = mp.mpc(0)
    for v in els:
        qv = q(v)
        # Fraction qv
        ang = 2 * mp.pi * mp.mpf(qv.numerator) / mp.mpf(qv.denominator)
        s += mp.e**(1j*ang)
    return s / mp.sqrt(n), n

def identify_c(tau, tol=mp.mpf if False else None):
    import mpmath as mp
    # tau should be e^{2 pi i c/8}
    best = None
    for c in range(8):
        z = mp.e**(2j*mp.pi*c/8)
        d = abs(tau - z)
        if best is None or d < best[0]:
            best = (d, c)
    return best

if __name__ == '__main__':
    import mpmath as mp
    mp.mp.dps = 60
    print("C_r(t):")
    for r in range(1,6):
        for t in [1,3,5,7]:
            mods,q = q_C(r,t)
            tau,n = gauss_sum_exact_numeric(mods,q)
            d,c = identify_c(tau)
            # formula
            eps = 0 if t % 8 in (1,7) else 1
            cf = (t + 4*r*eps) % 8
            print(f"r={r} t={t}: c={c} formula={cf} |tau|={abs(tau)} err={d}")
    print("E_r, F_r:")
    for r in range(1,6):
        for name,(mods,q) in [('E',q_E(r)),('F',q_F(r))]:
            tau,n = gauss_sum_exact_numeric(mods,q)
            d,c = identify_c(tau)
            print(name, r, "c=",c, "cf=", (0 if name=='E' else 4*r)%8, "|tau|=",abs(tau), "err=",d)
