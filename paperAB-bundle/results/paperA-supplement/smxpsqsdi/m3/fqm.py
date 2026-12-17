"""Finite quadratic modules (2-primary), exact Brown invariant.

A finite quadratic module is A = prod_i Z/2^{k_i}, with
  q(x) = sum_i a_i x_i^2 + sum_{i<j} b_ij x_i x_j   mod 1,
where a_i in Q/Z and b_ij = b(e_i,e_j) in Q/Z (polar form).
Well-definedness: 2^{2 k_i} a_i = 0 and 2^{k_i} b_ij = 0 for all j.
The polar form is b(x,y) = 2 sum_i a_i x_i y_i + sum_{i<j} b_ij (x_i y_j + x_j y_i).
"""
from fractions import Fraction
import cmath, math
from itertools import product

def mod1(x):
    x = Fraction(x)
    return x - math.floor(x)

def fdiff(x, den):
    """Represent x - round(x) mod 1 as an integer multiple of 1/den (x Fraction)."""
    y = Fraction(x).limit_denominator(10**12)
    v = y*den
    assert v.denominator == 1, (x, den, v)
    return int(v) % den

class FQM:
    def __init__(self, invs, a, b):
        self.invs = tuple(invs)
        n = len(self.invs)
        self.a = tuple(mod1(v) for v in a)
        self.b = [[Fraction(0)]*n for _ in range(n)]
        for (i,j),v in b.items():
            self.b[i][j] = Fraction(v)
            self.b[j][i] = Fraction(v)
        for i,k in enumerate(self.invs):
            assert mod1((2**(2*k))*self.a[i]) == 0, (i, self.a[i])
            for j in range(n):
                assert mod1((2**min(k,self.invs[j]))*self.b[i][j]) == 0, (i,j)

    def order(self):
        o=1
        for k in self.invs: o*=2**k
        return o

    def elements(self):
        return product(*[range(2**k) for k in self.invs])

    def q(self, tup):
        n=len(self.invs); s=Fraction(0)
        for i in range(n):
            s += self.a[i]*tup[i]*tup[i]
        for i in range(n):
            for j in range(i+1,n):
                s += self.b[i][j]*tup[i]*tup[j]
        return mod1(s)

    def polar(self, x, y):
        n=len(self.invs); s=Fraction(0)
        for i in range(n):
            s += 2*self.a[i]*x[i]*y[i]
        for i in range(n):
            for j in range(i+1,n):
                s += self.b[i][j]*(x[i]*y[j]+x[j]*y[i])
        return mod1(s)

    def is_nondegenerate(self):
        # b: A x A -> Q/Z nondegenerate iff for every nonzero x in A there is y with b(x,y)!=0
        n=len(self.invs)
        # build integer matrix den*B with common den = lcm of denominators of a,b times 2
        items = list(self.elements())
        for x in items:
            if any(x):
                if not any(mod1(self.polar(x,y)) != 0 for y in items):
                    return False
        return True

    def values(self):
        return sorted({self.q(t) for t in self.elements()})

    def gauss_sum(self):
        z=0j
        for t in self.elements():
            z += cmath.exp(2j*math.pi*float(self.q(t)))
        return z

    def tau(self):
        return self.gauss_sum()/math.sqrt(self.order())

    def brown(self, tol=1e-6):
        tau=self.tau()
        if abs(abs(tau)-1) > 1e-5:
            return None, tau
        ph=cmath.phase(tau)/(2*math.pi)*8
        k=int(round(ph))%8
        assert abs(cmath.exp(2j*math.pi*k/8)-tau) < 1e-5, (tau,k)
        return k, tau

    def direct_sum(self, other):
        invs = self.invs + other.invs
        a = list(self.a) + list(other.a)
        n1=len(self.invs); n2=len(other.invs)
        b={}
        for i in range(n1):
            for j in range(n1):
                if i<j: b[(i,j)] = self.b[i][j]
        for i in range(n2):
            for j in range(n2):
                if i<j: b[(n1+i,n1+j)] = other.b[i][j]
        return FQM(invs,a,b)

    def __repr__(self):
        return f"FQM(invs={self.invs}, a={self.a}, b={[ (i,j,str(self.b[i][j])) for i in range(len(self.invs)) for j in range(i+1,len(self.invs)) if self.b[i][j]!=0 ]})"

def C(r,t):
    return FQM([r],[Fraction(t,2**(r+1))],{})

def E(r):
    return FQM([r,r],[0,0],{(0,1):Fraction(1,2**r)})

def F(r):
    # q(x,y) = (x^2+xy+y^2)/2^r
    return FQM([r,r],[Fraction(1,2**r),Fraction(1,2**r)],{(0,1):Fraction(1,2**r)})

def O(p,k,u):
    # odd primary block: Z/p^k, u x^2/p^k
    return FQM([k],[Fraction(u,p**k)],{})

def direct_sum_list(lst):
    from functools import reduce
    return reduce(lambda x,y: x.direct_sum(y), lst)

if __name__=="__main__":
    for name,Q in [("C1(1)",C(1,1)),("C1(3)",C(1,3)),("C1(5)",C(1,5)),("C2(1)",C(2,1)),
                   ("C2(3)",C(2,3)),("C2(5)",C(2,5)),("C3(1)",C(3,1)),
                   ("E1",E(1)),("E2",E(2)),("F1",F(1)),("F2",F(2)),
                   ("C1(1)^2",C(1,1).direct_sum(C(1,1))),("C1(1)+C1(3)",C(1,1).direct_sum(C(1,3)))]:
        Q2 = Q
        print(name, "order",Q2.order(),"nondeg",Q2.is_nondegenerate(),"values",Q2.values(),"brown",Q2.brown()[0])
