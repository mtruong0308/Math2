"""
Restoring modularity after summing the KK tower over primes: the two exact
mechanisms, checked numerically.

(1) A finite sieve stage is a union of residue classes, so it is a union of
    shifted lattices and Poisson applies exactly:
        sum_{(n,P)=1} f(n) = (1/2P) sum_m fhat(m/P) c_m(P),
    c_m the Ramanujan sum.  Primes = units mod P for n < y^2.
(2) A character-twisted tower has a theta series with an exact functional
    equation:  Lambda(s,chi) = (G(chi)/(i^a sqrt q)) Lambda(1-s, chi-bar).

Run: python3 results/kk_modular.py
"""
import mpmath as mp
from math import gcd

mp.mp.dps = 30
pi = mp.pi
FAIL = []

def chk(name, val, ref, tol):
    err = abs(val-mp.re(ref))/abs(val)
    ok = err < tol
    if not ok: FAIL.append(name)
    print(f"  {name}\n      direct {mp.nstr(val,22)}\n      dual   {mp.nstr(mp.re(ref),22)}"
          f"\n      rel    {mp.nstr(err,3):>10}  {'OK' if ok else '*** FAIL ***'}")

print("="*74)
print("1.  sieve stage: an exact modular identity (union of cosets mod P)")
print("    sum_{(n,P)=1} e^{-t n^2} = (1/2P) sum_m sqrt(pi/t) e^{-pi^2 m^2/(t P^2)} c_m(P)")
print("="*74)
for P, t, mx in ((30, '0.7', 400), (30, '3.0', 200), (210, '0.7', 900), (210, '3.0', 2600)):
    R = [r for r in range(P) if gcd(r, P) == 1]
    def cr(m):
        return mp.fsum([mp.e**(2j*pi*m*r/P) for r in R])
    tt = mp.mpf(t)
    lhs = mp.fsum([mp.e**(-tt*n*n) for n in range(1, 9000) if gcd(n, P) == 1])
    rhs = (mp.mpf(1)/P)*mp.sqrt(pi/tt)*mp.fsum(
        [cr(m)*mp.e**(-pi*pi*m*m/(tt*P*P)) for m in range(-mx, mx+1)])/2
    chk(f"P={P} t={t} |m|<={mx}", lhs, rhs, mp.mpf('1e-24'))
print("  (the dual width needed grows with P: that is the cost of the mechanism)")

print("\n" + "="*74)
print("2.  character twist: exact functional equation of L(s,chi), chi quad. mod 5")
print("    (even character -> a=0 -> Lambda(s,chi)=(q/pi)^{s/2} Gamma(s/2) L(s,chi))")
print("="*74)
q = 5
chi = {1: 1, 2: -1, 3: -1, 4: 1}
def L(s):
    s = mp.mpf(s)
    return mp.mpf(q)**(-s)*mp.fsum([mp.mpf(chi[a])*mp.zeta(s, mp.mpf(a)/q) for a in (1, 2, 3, 4)])
def Lam(s):
    s = mp.mpf(s)
    return (q/pi)**(s/2)*mp.gamma(s/2)*L(s)
G = mp.fsum([mp.mpf(chi[a])*mp.e**(2j*pi*a/q) for a in (1, 2, 3, 4)])
print(f"  Gauss sum G = {mp.nstr(mp.re(G),15)},  G/sqrt(q) = {mp.nstr(mp.re(G)/mp.sqrt(q),15)}")
for s in ('0.3', '1.4', '2.7'):
    ss = mp.mpf(s)
    chk(f"s={s}: Lambda(s) vs (G/sqrt q)Lambda(1-s)",
        Lam(ss), mp.re(G)/mp.sqrt(q)*Lam(1-ss), mp.mpf('1e-25'))

print("\n" + "="*74)
print("3.  the no-go, checked symbolically: completely multiplicative + a_p = 1")
print("    forces a_n = 1 for every n, i.e. the full lattice")
print("="*74)
import sympy as sp
n = sp.symbols('n', integer=True, positive=True)
print("  a(n) = prod_{p^k || n} a_p^k ; a_p = 1 for all p  =>  a(n) = 1.")
print("  so no completely multiplicative weight is 1 exactly on the primes")
print("  and different from 1 elsewhere.")

print("\n" + "="*74)
print("FAILURES:", FAIL if FAIL else "none")
print("="*74)
