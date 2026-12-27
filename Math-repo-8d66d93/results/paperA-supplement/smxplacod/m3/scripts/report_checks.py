"""Exact/numerical checks for report.md (m3, direction d2: Clifford/Brauer-Wall)."""
from fractions import Fraction
from itertools import product
import mpmath as mp
mp.mp.dps = 60

def elements(mods): return list(product(*[range(m) for m in mods]))
def red(fr):
    fr = Fraction(fr)
    return fr - (fr.numerator // fr.denominator)
def gauss_c(mods, q):
    els = elements(mods); n = len(els); s = mp.mpc(0)
    for v in els:
        fr = red(q(v))
        s += mp.e**(2j*mp.pi*mp.mpf(fr.numerator)/mp.mpf(fr.denominator))
    tau = s/mp.sqrt(n)
    d, c = min((abs(tau - mp.e**(2j*mp.pi*k/8)), k) for k in range(8))
    return c, tau, d

def auts(mods):
    els = elements(mods); r = len(mods)
    gens = [tuple(1 if i==j else 0 for i in range(r)) for j in range(r)]
    def order(v):
        from math import gcd
        o = 1
        for m,x in zip(mods,v):
            oo = 1 if x==0 else m//gcd(x,m)
            o = o*oo//gcd(o,oo)
        return o
    cands = [[v for v in els if order(v)==order(g)] for g in gens]
    out = []
    for imgs in product(*cands):
        # generate subgroup
        cur = {tuple([0]*r)}; ch=True
        while ch:
            ch=False
            for x in list(cur):
                for y in imgs:
                    z = tuple((a+b)%m for a,b,m in zip(x,y,mods))
                    if z not in cur: cur.add(z); ch=True
        if len(cur)!=len(els): continue
        f = {}
        for v in els:
            w = [0]*r
            for i,vi in enumerate(v):
                for j in range(r): w[j] = (w[j] + vi*imgs[i][j]) % mods[j]
            f[v] = tuple(w)
        out.append(f)
    return out

def isometric(mods, q1, q2):
    return any(all(red(q1(v)-q2(f[v]))==0 for v in elements(mods)) for f in auts(mods))

# 1. Block formulas verified for C_r(t), E_r, F_r, odd blocks
print("== block checks ==")
def Cq(r,t):
    m=2**r
    return ([m], lambda v: Fraction(t*(v[0]%m)**2, 2**(r+1)))
def Eq(r):
    m=2**r
    return ([m,m], lambda v: Fraction(v[0]*v[1], m))
def Fq(r):
    m=2**r
    return ([m,m], lambda v: Fraction(v[0]**2+v[0]*v[1]+v[1]**2, m))
ok=True
for r in range(1,5):
    for t in [1,3,5,7]:
        c,_,_=gauss_c(*Cq(r,t))
        eps=0 if t%8 in (1,7) else 1
        cf=(t+4*r*eps)%8
        ok &= (c==cf)
for r in range(1,5):
    c,_,_=gauss_c(*Eq(r)); ok &= (c==0)
    c,_,_=gauss_c(*Fq(r)); ok &= (c==(4*r)%8)
for p in [3,5,7,11,13]:
    for k in [1,2,3]:
        if p**k>200: continue
        for a in range(1,p):
            c,_,_=gauss_c([p**k], lambda v,a=a,p=p,k=k: Fraction(a*(v[0]%(p**k))**2, p**k))
            leg=1 if pow(a,(p-1)//2,p)==1 else -1
            if k%2==0: cf=0
            elif p%4==1: cf=0 if leg==1 else 4
            else: cf=2 if leg==1 else 6
            ok &= (c==cf)
print("block formula checks pass:", ok)

# 2. F_1 = (Z2^2, (x^2+xy+y^2)/2): q=-q, c=4
def qF1(v): return Fraction(v[0]**2+v[0]*v[1]+v[1]**2,2)
print("F1: c=", gauss_c([2,2], qF1)[0],
      " q=-q:", all(red(qF1(v)+qF1(v))==0 for v in elements([2,2])))

# 3. parity: Z4 c=1 vs Z2^2 (1/4,1/4) c=2 both order 4
print("Z4 x^2/8 c=", gauss_c([4], lambda v: Fraction(v[0]**2,8))[0],
      "; Z2^2 (1/4,1/4) c=", gauss_c([2,2], lambda v: Fraction(v[0]**2+v[1]**2,4))[0])

# 4. relations shifting s by 8
# R1: C1(3)+C2(5) vs C1(1)+C2(3) on Z2 x Z4
qL=lambda v: Fraction(3*v[0]**2,4)+Fraction(5*v[1]**2,8)
qR=lambda v: Fraction(1*v[0]**2,4)+Fraction(3*v[1]**2,8)
print("R1 C1(3)+C2(5) iso C1(1)+C2(3):", isometric([2,4], qL, qR),
      " cL,cR=", gauss_c([2,4],qL)[0], gauss_c([2,4],qR)[0])
# R2: F1+F1 vs E1+E1 on Z2^4
qF1F1=lambda v: Fraction(v[0]**2+v[0]*v[1]+v[1]**2,2)+Fraction(v[2]**2+v[2]*v[3]+v[3]**2,2)
qE1E1=lambda v: Fraction(v[0]*v[1],2)+Fraction(v[2]*v[3],2)
print("R2 F1+F1 iso E1+E1:", isometric([2,2,2,2], qF1F1, qE1E1),
      " cL,cR=", gauss_c([2,2,2,2],qF1F1)[0], gauss_c([2,2,2,2],qE1E1)[0])
# R3: O(3,1,1)^2 vs O(3,1,2)^2 on Z3^2: J^T J = -I mod 3
J=((1,1),(1,-1))
def q311(v): return Fraction(v[0]**2+v[1]**2,3)
def q312(v): return Fraction(2*(v[0]**2+v[1]**2),3)
print("R3 O(3,1,1)^2 iso O(3,1,2)^2:", isometric([3,3], q311, q312),
      " cL,cR=", gauss_c([3,3],q311)[0], gauss_c([3,3],q312)[0])

# 5. reality.tex examples c and s (s from chosen block decomposition)
ex = [
 ("Z25 a^2/25", [25], lambda v: Fraction(v[0]**2,25), "O(5,2,1)", 0),
 ("Z9 x^2/9", [9], lambda v: Fraction(v[0]**2,9), "O(3,2,1)", 0),
 ("Z3^2 (x2+y2)/3", [3,3], lambda v: Fraction(v[0]**2+v[1]**2,3), "O(3,1,1)^2", 4),
 ("Z4xZ2 3x2/8+y2/4", [4,2], lambda v: Fraction(3*v[0]**2,8)+Fraction(v[1]**2,4), "C2(3)+C1(1)", 4),
 ("order12 Z2^2xZ3 (1/4,1/4,2/3)", [2,2,3], lambda v: Fraction(v[0]**2,4)+Fraction(v[1]**2,4)+Fraction(2*v[2]**2,3), "C1(1)^2+O(3,1,2)", 0),
 ("Z8xZ2 C 3x2/16+y2/4", [8,2], lambda v: Fraction(3*v[0]**2,16)+Fraction(v[1]**2,4), "C3(3)+C1(1)", 0),
 ("B Z4xZ2 x2/8+y2/4+xy/2", [4,2], lambda v: Fraction(v[0]**2,8)+Fraction(v[1]**2,4)+Fraction(v[0]*v[1],2), "C2(1)+C1(3)", 0),
 ("A0 Z8^2 (x2+3y2)/16", [8,8], lambda v: Fraction(v[0]**2+3*v[1]**2,16), "C3(1)+C3(3)", 0),
 ("Q0=K0perp/K0 ~ F2", [4,4], lambda v: Fraction(v[0]**2+v[0]*v[1]+v[1]**2,4), "F2", 0),
 ("A1 order256", [2,2,8,8], lambda v: Fraction(v[0]**2,4)+Fraction(3*v[1]**2,4)+Fraction(v[2]**2+7*v[3]**2,16), "C1(1)+C1(3)+C3(1)+C3(7)", 0),
]
print("== examples ==")
for name,mods,q,dec,s in ex:
    c,tau,err=gauss_c(mods,q)
    print(f"{name}: c={c}, s={s}, c==s mod8: {(c-s)%8==0}, |tau|={mp.nstr(abs(tau),6)}")
