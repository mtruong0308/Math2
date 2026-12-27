from fractions import Fraction
from itertools import product
import mpmath as mp
mp.mp.dps = 60

def elements(mods):
    return list(product(*[range(m) for m in mods]))

def q_mod1(qv):
    return qv - (qv.numerator // qv.denominator)  # not used

def gauss_c(mods, q):
    els = elements(mods)
    n = len(els)
    s = mp.mpc(0)
    for v in els:
        qv = q(v)
        ang = 2*mp.pi*mp.mpf(qv.numerator)/mp.mpf(qv.denominator)
        s += mp.e**(1j*ang)
    tau = s/mp.sqrt(n)
    best = min((abs(tau - mp.e**(2j*mp.pi*c/8)), c) for c in range(8))
    return best[1], tau, best[0]

def auts(mods):
    # all group automorphisms of product of cyclic groups via images of generators
    els = elements(mods)
    gens = []
    for i,m in enumerate(mods):
        e = [0]*len(mods); e[i]=1
        gens.append(tuple(e))
    auts_list = []
    # backtracking assign images of gens with correct orders and generating
    def order(v):
        o = 1
        for m,x in zip(mods,v):
            # order of x mod m
            oo = 1 if x==0 else m//__import__('math').gcd(x,m)
            o = o*oo//__import__('math').gcd(o,oo)
        return o
    from itertools import permutations
    candidates = [[v for v in els if order(v)==order(g)] for g in gens]
    def is_gen(imgs):
        # check generated subgroup size = |G|
        cur = {tuple([0]*len(mods))}
        changed=True
        while changed:
            changed=False
            for x in list(cur):
                for y in imgs:
                    z = tuple((a+b)%m for a,b,m in zip(x,y,mods))
                    if z not in cur:
                        cur.add(z); changed=True
        return len(cur)==len(els)
    for imgs in product(*candidates):
        if is_gen(imgs):
            # build map
            mpdict = {}
            for v in els:
                # v = sum v_i * gen_i
                w = [0]*len(mods)
                for vi, gi in zip(v, gens):
                    img = imgs[gens.index(gi)] if False else None
                # compute directly
                w = tuple(sum(vi*imgs[i][j] for i,vi in enumerate(v)) % mods[j] for j in range(len(mods)))
                mpdict[v] = w
            auts_list.append(mpdict)
    return auts_list

def isometric(mods1,q1,mods2,q2):
    assert mods1==mods2, (mods1,mods2)
    els = elements(mods1)
    for f in auts(mods1):
        ok=True
        for v in els:
            if q1(v) != q2(f[v]):
                ok=False; break
        if ok:
            return f
    return None

# Q0 = (Z4)^2 with q(1,0)=3/4, q(0,1)=1/4, b(e1,e2)=3/4
# q(x,y)=3/4 x^2 + 1/4 y^2 + 3/4 x y
def q_Q0(v):
    x,y=v
    return Fraction(3*x*x + y*y + 3*x*y, 4)

def q_E2(v):
    x,y=v
    return Fraction(x*y, 4)
def q_F2(v):
    x,y=v
    return Fraction(x*x + x*y + y*y, 4)

for name,qq in [('E2',q_E2),('F2',q_F2)]:
    f = isometric([4,4], q_Q0, [4,4], qq)
    print("Q0 iso to", name, "?", f is not None, f)

# B = Z4 x Z2, qB=x^2/8+y^2/4+xy/2
def q_B(v):
    x,y=v
    return Fraction(x*x,8)+Fraction(y*y,4)+Fraction(x*y,2)

def q_C2C1(t,u):
    def q(v):
        x,y=v
        return Fraction(t*x*x,8)+Fraction(u*y*y,4)
    return q

for t in [1,3,5,7]:
    for u in [1,3]:
        f = isometric([4,2], q_B, [4,2], q_C2C1(t,u))
        if f is not None:
            print("B iso to C_2(",t,") + C_1(",u,"):", f)

# verify c for examples
examples = {
 'Q0': ([4,4], q_Q0),
 'A0': ([8,8], lambda v: Fraction(v[0]**2 + 3*v[1]**2,16)),
 'B': ([4,2], q_B),
 'C': ([8,2], lambda v: Fraction(3*v[0]**2,16)+Fraction(v[1]**2,4)),
 'A1': ([2,2,8,8], lambda v: Fraction(v[0]**2,4)+Fraction(3*v[1]**2,4)+Fraction(v[2]**2+7*v[3]**2,16)),
 'order12': ([2,2,3], lambda v: Fraction(v[0]**2,4)+Fraction(v[1]**2,4)+Fraction(2*v[2]**2,3)),
 'Z3^2': ([3,3], lambda v: Fraction(v[0]**2+v[1]**2,3)),
 'Z4xZ2': ([4,2], lambda v: Fraction(3*v[0]**2,8)+Fraction(v[1]**2,4)),
}
for name,(mods,q) in examples.items():
    c,tau,err = gauss_c(mods,q)
    print(name, "c=",c, "err=", mp.nstr(err,5), "tau=", mp.nstr(tau,12))
