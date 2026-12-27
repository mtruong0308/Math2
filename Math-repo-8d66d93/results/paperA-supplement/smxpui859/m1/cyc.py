"""Exact arithmetic in Z[zeta_N] = Z[x]/Phi_N(x)."""
from math import lcm
from functools import lru_cache

@lru_cache(maxsize=None)
def cyclotomic_coeffs(N):
    # integer coefficients of Phi_N(x), monic, length phi(N)+1
    from sympy import symbols, cyclotomic_poly, Poly
    x = symbols('x')
    p = Poly(cyclotomic_poly(N, x), x)
    coeffs = [int(p.coeff_monomial(x**i)) for i in range(p.degree()+1)]
    assert coeffs[-1] == 1
    return tuple(coeffs)

class Cyc:
    def __init__(self, N):
        self.N = N
        self.phi = cyclotomic_coeffs(N)
        self.d = len(self.phi)-1
    def zero(self):
        return [0]*self.d
    def one(self):
        z=self.zero(); z[0]=1; return z
    def zeta(self, e):
        e %= self.N
        # x^e mod Phi
        return self._reduce_pow(e)
    def _reduce_pow(self, e):
        # compute x^e mod Phi by repeated multiply by x
        z = self.zero(); z[0]=1
        for _ in range(e):
            z = self.mul_x(z)
        return z
    def mul_x(self, a):
        # multiply by x mod Phi
        d = self.d
        out = [0]*(d+1)
        for i in range(d):
            out[i+1] += a[i]
        # reduce x^d
        c = out[d]
        if c:
            for i in range(d):
                out[i] -= c*self.phi[i]
        return out[:d]
    def add(self, a, b):
        return [a[i]+b[i] for i in range(self.d)]
    def sub(self, a, b):
        return [a[i]-b[i] for i in range(self.d)]
    def mul(self, a, b):
        d = self.d
        conv = [0]*(2*d-1)
        for i,ai in enumerate(a):
            if ai:
                for j,bj in enumerate(b):
                    if bj: conv[i+j] += ai*bj
        # reduce from top
        for k in range(len(conv)-1, d-1, -1):
            c = conv[k]
            if c:
                # x^k = x^{k-d} x^d = - sum phi_i x^{k-d+i}
                for i in range(d):
                    conv[k-d+i] -= c*self.phi[i]
        return conv[:d]
    def scale(self, a, k):
        return [k*x for x in a]
    def is_zero(self, a):
        return all(x==0 for x in a)
    def eq(self, a, b):
        return a == b
    def conj(self, a):
        # complex conjugation zeta -> zeta^{-1}
        out = self.zero()
        for i,ai in enumerate(a):
            if ai:
                out = self.add(out, self.scale(self.zeta(-i), ai))
        return out
