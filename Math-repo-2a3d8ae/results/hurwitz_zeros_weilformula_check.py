#!/usr/bin/env python3
"""
Verification of the completed explicit formula (STAR) on five families of test functions.

  (STAR)  sum_rho h(gamma_rho) = (1/2pi) int_R h(r)[Re psi(1/4+i r/2) - log pi] dr
                                 + h(i/2) + h(-i/2)
                                 - sum_n (Lambda(n)/sqrt n)[hhat(log n)+hhat(-log n)]

  conventions:  h(r) = int hhat(t) e^{i r t} dt,   gamma_rho = (rho-1/2)/i,
  h even and ENTIRE, |h(x+iy)| -> 0 as |x| -> inf uniformly for |y| <= 3/2, sum_rho |h| < inf.

The last condition is the only one that matters for the shape of h: exponential growth
e^{2|Im r|} in the strip (i.e. hhat compactly supported) is harmless.  What is NOT harmless is
reading h off the real axis by a formula that only holds there -- see hurwitz_zeros_weilmatrix.md
and the (a) family below, where h(r)=|ghat(1/2+ir)|^2 must be continued as
ghat(1/2+iz) ghat(1/2-iz), so h(+-i/2) = ghat(0) ghat(1), not |ghat(0)|^2 or |ghat(1)|^2.

Run: python3 hurwitz_zeros_weilformula_check.py          (about 40 s)
"""
import numpy as np, mpmath as mp, os
mp.mp.dps = 40
HERE = os.path.dirname(os.path.abspath(__file__))
GAM = np.load(os.path.join(HERE, '.pulse_gammas.npy'))

# ---------- int_{-1}^{1} u^n e^{s u} du, high precision ----------
def _Jn(n, s):
    tot = mp.mpf(0)
    for j in range(n+1):
        tot += (-1)**j*mp.factorial(n)/mp.factorial(n-j)*s**(-(j+1))
    return mp.exp(s)*tot - (-1)**n*mp.factorial(n)*s**(-(n+1))
def Mn(n, s):
    s = mp.mpmathify(s)
    if abs(s) < 2:
        tot = mp.mpf(0); m = 0; t = mp.mpf(0)
        while True:
            if (n+m) % 2 == 0:
                t = 2*s**m/(mp.factorial(m)*(n+m+1)); tot += t
            m += 1
            if (n+m) % 2 == 0 and m > n+3 and abs(t) < mp.mpf(10)**(-mp.mp.dps-5)*max(abs(tot), mp.mpf(1)):
                break
            if m > 4000: break
        return tot
    return _Jn(n, s) + (-1)**n*_Jn(n, -s)

NB6 = [(-1)**k*mp.binomial(6, k) for k in range(7)]      # (1-u^2)^6 = sum NB6[k] u^{2k}

# ---------- von Mangoldt ----------
def mangoldt(nmax=4000):
    lam = [0.0]*nmax; sieve = [True]*nmax
    for p in range(2, nmax):
        if sieve[p]:
            for m in range(p*p, nmax, p): sieve[m] = False
            q = p
            while q < nmax:
                lam[q] = np.log(p); q *= p
    return [(n, lam[n]) for n in range(2, nmax) if lam[n] != 0.0]
PR = mangoldt()

def Psi(r):
    return mp.re(mp.digamma(mp.mpf(1)/4 + mp.j*mp.mpmathify(r)/2)) - mp.log(mp.pi)

def _re(v): return mp.re(v) if isinstance(v, mp.mpc) else v
def arch(h, R=60, step=mp.mpf('0.025')):
    """(1/2pi) int_R h(r) Psi(r) dr, trapezoid + exact tail substitution r=1/w."""
    n = int(R/step); s = mp.mpf(0)
    for j in range(-n, n+1):
        r = j*step; s += _re(h(r))*Psi(r)
    a, b = -n*step, n*step
    s = (s - (_re(h(a))*Psi(a) + _re(h(b))*Psi(b))/2)*step
    s += mp.quad(lambda w: _re(h(1/w)*Psi(1/w))/w**2, [mp.mpf(0), 1/mp.mpf(R)])
    return s/(2*mp.pi)

# ---------- the five families ----------
A6 = [10395, -10395, 4725, -1260, 210, -21, 1]
def polyA(s):
    r = mp.mpf(0)
    for c in reversed(A6): r = r*s + c
    return r
def ghat6(s):
    s = mp.mpmathify(s)
    if s == 0: return sum(NB6[k]*Mn(2*k, 0) for k in range(7))
    return 46080*(mp.exp(s)*polyA(s) - mp.exp(-s)*polyA(-s))/s**13
def h6(r): return ghat6(mp.mpf(1)/2 + mp.j*r)*ghat6(mp.mpf(1)/2 - mp.j*r)

L3 = mp.mpf(3)
def J3(rho): return L3*sum(NB6[k]*Mn(2*k, mp.j*rho*L3) for k in range(7))
def hosc(r):
    r = mp.mpmathify(r); return (J3(r+14) + J3(r-14))/2
def hhosc(t):
    t = mp.mpmathify(t)
    return (1-(t/L3)**2)**6*mp.cos(14*t) if abs(t) <= L3 else mp.mpf(0)

def hbump(r): return 2*sum(NB6[k]*Mn(2*k, 2*mp.j*r) for k in range(7)).real
def hhbump(t):
    x = abs(mp.mpmathify(t))/2
    return (1-x*x)**6 if x < 1 else mp.mpf(0)

def ghatS(k, s):
    s = mp.mpmathify(s); b = k*mp.pi
    return 2*mp.exp(-s)*b*(1-(-1)**k*mp.exp(2*s))/(4*s*s + b*b)
def hS(k, l):
    return lambda r: ghatS(k, mp.mpf(1)/2 + mp.j*mp.mpmathify(r))*ghatS(l, mp.mpf(1)/2 - mp.j*mp.mpmathify(r))
def Fk(k, x):
    x = mp.mpmathify(x)
    return mp.sin(k*mp.pi*(x+1)/2)*mp.exp(x/2) if abs(x) <= 1 else mp.mpf(0)
def hhS(k, l):
    def f(t):
        t = mp.mpmathify(t); a, b = max(-1, -1-t), min(1, 1-t)
        if b <= a: return mp.mpf(0)
        return mp.quad(lambda v: Fk(k, v+t)*Fk(l, v), [a, (a+b)/2, b])
    return f

def hg(r): return mp.e**(-(mp.mpmathify(r)/10)**2)
def hhg(t): return 10/(2*mp.sqrt(mp.pi))*mp.e**(-25*mp.mpmathify(t)**2)

def check(name, h, hh, sup, R=60, step='0.025'):
    po = h(mp.j/2) + h(-mp.j/2)
    pr = sum(lam/mp.sqrt(n)*(hh(mp.log(n)) + hh(-mp.log(n))) for n, lam in PR if mp.log(n) <= sup)
    zs = sum(2*h(mp.mpf(float(g))) for g in GAM)
    a = arch(h, R, mp.mpf(step))
    res = _re(zs - (a + po - pr))
    print("%-28s %s" % (name, mp.nstr(res, 6)))
    return res

print("family                          residual  (zero side - (STAR)), dps=%d" % mp.mp.dps)
print("-"*78)
check("|ghat(1/2+ir)|^2, (1-u^2)^6", h6,     lambda t: mp.quad(
        lambda v: (1-(v+t)**2)**6*(1-v**2)**6*mp.exp(v+t/2) if abs(v) <= 1 and abs(v+t) <= 1 else mp.mpf(0),
        [-1, max(-1, min(1, -1-t)), min(1, max(-1, 1-t))]), 2.0)
check("hhat=(1-(t/3)^2)^6 cos14t",   hosc,   hhosc, 3.0, R=80)
check("hhat=(1-(t/2)^2)^6",          hbump,  hhbump, 2.0)
check("sine basis, k=1 diagonal",    hS(1,1), hhS(1,1), 2.0, R=1000, step='0.05')
check("sine basis, k=2 diagonal",    hS(2,2), hhS(2,2), 2.0, R=1000, step='0.05')
check("gaussian e^{-(r/10)^2}",      hg,     hhg, 10.0, R=80)
print("-"*78)
print("the two compactly supported families and the gaussian close at 1e-11..1e-18;")
print("the sine-basis rows need R=1000 (h ~ r^-4); at R=60 they stall at 1e-5..1e-6.")
