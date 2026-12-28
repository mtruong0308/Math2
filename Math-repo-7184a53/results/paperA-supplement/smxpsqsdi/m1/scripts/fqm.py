from fractions import Fraction
from collections import Counter
import itertools, cmath, math

def mod1(x): return x - math.floor(x)

def C(r, t):
    # (Z/2^r, t x^2 / 2^{r+1})
    n = 1 << r
    d = 1 << (r+1)
    return [Fraction((t*x*x) % d, d) for x in range(n)]

def E(r):
    # ((Z/2^r)^2, xy / 2^r)
    n = 1 << r
    d = 1 << r
    return [Fraction((x*y) % d, d) for x in range(n) for y in range(n)]

def F(r):
    # ((Z/2^r)^2, (x^2+xy+y^2)/2^r)
    n = 1 << r
    d = 1 << r
    return [Fraction((x*x + x*y + y*y) % d, d) for x in range(n) for y in range(n)]

def direct_sum(q1, q2):
    # q1 on Z/n1 x..., q2 on Z/n2 x...; need group structure elements list
    # we store only q tables; assume groups are products of cyclic with known exponents? We'll pass groups separately.
    pass

def gauss_beta(q):
    N = len(q)
    tau = sum(cmath.exp(2j*math.pi*float(x)) for x in q)/math.sqrt(N)
    for b in range(8):
        if abs(tau - cmath.exp(2j*math.pi*b/8)) < 1e-6:
            return b
    return None

def dist(q):
    return Counter(q)

def summary(name, q):
    print(name, "order", len(q), "beta", gauss_beta(q), "dist", sorted((str(k),v) for k,v in dist(q).items()))

if __name__ == "__main__":
    for r in [1,2,3]:
        for t in [1,3,5,7]:
            if r==1 and t in [5,7]:
                continue
            q=C(r,t); summary(f"C_{r}({t})", q)
    for r in [1,2]:
        summary(f"E_{r}", E(r)); summary(f"F_{r}", F(r))
