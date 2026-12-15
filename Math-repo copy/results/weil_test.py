#!/usr/bin/env python3
"""
A numerical test of Weil's explicit formula for simple test functions.

For a smooth w supported in (0, inf) put  W(rho) = int_0^inf w(u) e^{rho u} du.
Then, summing over the nontrivial zeros,

  sum_rho W(rho)/rho  =  int w(u) e^u du  -  log(2pi) int w du
                          - (1/2) int w(u) log(1 - e^{-2u}) du
                          - sum_{p^k} (log p) int_{log p^k}^inf w(u) du ,

an identity whose right-hand side contains no zeros.  The script verifies it for three
windows, then repeats the sum with one zero pair moved off the line (to 0.6 +- i*gamma
and 0.4 +- i*gamma, as the functional equation requires) and shows that the same
functional no longer equals the prime side.

Run: python3 weil_test.py        (~2 minutes at mp.dps = 30)
"""
import mpmath as mp
mp.mp.dps = 30
gammas = [mp.im(mp.zetazero(k)) for k in range(1, 301)]

def make(a, b):
    a, b = mp.mpf(a), mp.mpf(b)
    def w(u):
        u = mp.mpf(u)
        if u <= a or u >= b: return mp.mpf(0)
        x = (2*u - (a+b))/(b-a)
        return mp.exp(-1/(1-x**2))
    def W(rho):
        return mp.quad(lambda u: w(u)*mp.e**(rho*u), [a, (a+b)/2, b], maxdegree=8)
    arch1 = mp.quad(lambda u: w(u)*mp.e**u, [a, b], maxdegree=8)
    arch2 = mp.log(2*mp.pi)*mp.quad(w, [a, b], maxdegree=8)
    arch3 = mp.mpf(1)/2*mp.quad(lambda u: w(u)*mp.log(1-mp.e**(-2*u)), [a, b], maxdegree=8)
    prime = mp.mpf(0)
    for p in (2, 3, 5, 7, 11, 13):
        q = p
        while q <= mp.e**b:
            prime += mp.log(p)*mp.quad(w, [mp.log(q), b], maxdegree=8)
            q *= p
    return w, W, arch1 - arch2 - arch3 - prime

for (a, b) in (('0.2', 1), ('0.5', 1), ('0.2', '0.8')):
    b = mp.log(10) if b == 1 else b
    w, W, P = make(a, b)
    Z = sum(W(mp.mpf(1)/2 + mp.j*g)/(mp.mpf(1)/2 + mp.j*g) +
            W(mp.mpf(1)/2 - mp.j*g)/(mp.mpf(1)/2 - mp.j*g) for g in gammas)
    print("w supported on [%.2f, %.2f]:  Z = %s   P = %s   |Z-P| = %.1e"
          % (float(a), float(b), mp.nstr(Z, 14), mp.nstr(P, 14), float(abs(Z-P))))

# the decisive experiment on the first one
a, b = mp.mpf('0.2'), mp.log(10)
w, W, P = make(a, b)
def term(rho): return W(rho)/rho
g1 = gammas[0]
on  = term(mp.mpf(1)/2 + mp.j*g1) + term(mp.mpf(1)/2 - mp.j*g1)
off = (term(mp.mpf('0.6') + mp.j*g1) + term(mp.mpf('0.6') - mp.j*g1)
     + term(mp.mpf('0.4') + mp.j*g1) + term(mp.mpf('0.4') - mp.j*g1))
Zon = sum(term(mp.mpf(1)/2 + mp.j*g) + term(mp.mpf(1)/2 - mp.j*g) for g in gammas)
print()
print("if the pair at 14.1347i were on the line:      Z = %s" % mp.nstr(Zon, 12))
print("if it were the quartet 0.6+-ig, 0.4+-ig:      Z = %s" % mp.nstr(Zon - on + off, 12))
print("prime side, which knows no zeros:               P = %s" % mp.nstr(P, 12))
print("mismatch introduced by that single off-line pair: %s"
      % mp.nstr(abs(Zon - on + off - P), 6))
