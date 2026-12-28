from fractions import Fraction
from itertools import product
import mpmath as mp
mp.mp.dps = 60

def elements(mods): return list(product(*[range(m) for m in mods]))
def gauss_c(mods,q):
    els=elements(mods); n=len(els)
    s=mp.mpc(0)
    for v in els:
        qv=q(v)
        # reduce fractional part
        fr=qv - (qv.numerator//qv.denominator)
        s+=mp.e**(2j*mp.pi*mp.mpf(fr.numerator)/mp.mpf(fr.denominator))
    tau=s/mp.sqrt(n)
    d,c=min((abs(tau-mp.e**(2j*mp.pi*k/8)),k) for k in range(8))
    return c,tau,d

def q_odd(p,k,a):
    m=p**k
    return ([m], lambda v: Fraction(a*(v[0]%m)**2,m))

# odd block formula
def c_odd_formula(p,k,a):
    # a unit mod p
    if k%2==0: return 0
    # Legendre symbol (a/p)
    leg = pow(a%p,(p-1)//2,p)
    leg = 1 if leg==1 else -1
    if p%4==1:
        return 0 if leg==1 else 4
    else:
        return 2 if leg==1 else 6

print("ODD BLOCKS")
for p in [3,5,7,11,13]:
    for k in [1,2,3,4]:
        if p**k>200: continue
        for a in range(1,p):
            from math import gcd
            if gcd(a,p)!=1: continue
            mods,q=q_odd(p,k,a)
            c,tau,d=gauss_c(mods,q)
            cf=c_odd_formula(p,k,a)
            if c!=cf:
                print("MISMATCH",p,k,a,c,cf)
        # print one line per (p,k)
        a=1 if p>2 else 1
        mods,q=q_odd(p,k,1)
        c,_,_=gauss_c(mods,q)
        print(f"p={p} k={k}: c(a=1)={c}, formula={c_odd_formula(p,k,1)}")

print()
print("REALITY.TEX EXAMPLES")
examples = {
 'Z25_q=a^2/25': ([25], lambda v: Fraction(v[0]**2,25)),
 'Z9_x^2/9': ([9], lambda v: Fraction(v[0]**2,9)),
 'Z3^2_sum': ([3,3], lambda v: Fraction(v[0]**2+v[1]**2,3)),
 'Z4xZ2_3x2/8+y2/4': ([4,2], lambda v: Fraction(3*v[0]**2,8)+Fraction(v[1]**2,4)),
 'Z2^2xZ3_order12': ([2,2,3], lambda v: Fraction(v[0]**2,4)+Fraction(v[1]**2,4)+Fraction(2*v[2]**2,3)),
 'Z8xZ2_C': ([8,2], lambda v: Fraction(3*v[0]**2,16)+Fraction(v[1]**2,4)),
 'B_Z4xZ2': ([4,2], lambda v: Fraction(v[0]**2,8)+Fraction(v[1]**2,4)+Fraction(v[0]*v[1],2)),
 'A0_Z8^2': ([8,8], lambda v: Fraction(v[0]**2+3*v[1]**2,16)),
 'Q0_Z4^2': ([4,4], lambda v: Fraction(3*v[0]**2+v[0]*v[1]*3+v[1]**2,4)),
 'A1_order256': ([2,2,8,8], lambda v: Fraction(v[0]**2,4)+Fraction(3*v[1]**2,4)+Fraction(v[2]**2+7*v[3]**2,16)),
 'Z2^2_14': ([2,2], lambda v: Fraction(v[0]**2+v[1]**2,4)),
}
for name,(mods,q) in examples.items():
    c,tau,d=gauss_c(mods,q)
    print(f"{name}: c={c} |tau|={mp.nstr(abs(tau),8)} err={mp.nstr(d,3)}")
