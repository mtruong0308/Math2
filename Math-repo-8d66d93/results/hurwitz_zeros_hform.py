#!/usr/bin/env python3
"""
A verified explicit formula in h-form, and where it breaks.

For h(r) = int hhat(t) e^{i r t} dt with hhat smooth and compactly supported, and
gamma_rho = (rho - 1/2)/i, the identity

    sum_{nontrivial rho} h(gamma_rho)
        = h(-i/2)                                (the pole at s = 1)
          - sum_{n>=1} h(i(2n+1/2))              (the trivial zeros s = -2n)
          - sum_n (Lambda(n)/sqrt n) [hhat(log n) + hhat(-log n)]     (the primes)

holds to 1e-8 whenever hhat is ONE-SIDED (supported in t > 0), and fails for two-sided
hhat because the trivial-zero series then diverges like e^{|t_max| (2n+1/2)}.

The script verifies the first claim on four windows and demonstrates the second.

Run: python3 hurwitz_zeros_hform.py
"""
import numpy as np, mpmath as mp
mp.mp.dps = 25
trapz = getattr(np, 'trapezoid', None) or np.trapz

gammas = np.array([float(mp.im(mp.zetazero(k))) for k in range(1, 401)])

def make(t0, t1, even=False):
    def hh(t):
        t = np.asarray(t, float); s = np.zeros_like(t); m = (t > t0) & (t < t1)
        x = 2*(t[m]-t0)/(t1-t0) - 1
        s[m] = np.exp(-1/np.maximum(1-x**2, 1e-12)); return s
    def H(t):
        return hh(np.abs(np.asarray(t, float))) if even else hh(np.asarray(t, float))
    def h(r):
        r = complex(r); lo = -t1 if even else t0
        t = np.linspace(lo, t1, 3001)
        return trapz(H(t)*np.exp(1j*r*t), t)
    return H, h

def Lam(n):
    for p in (2, 3, 5, 7, 11, 13, 17, 19):
        if n % p == 0:
            m = n
            while m % p == 0: m //= p
            return np.log(p) if m == 1 else 0.0
    return 0.0

print("one-sided hhat (the identity holds):")
for (t0, t1) in ((0.4, 1.1), (0.05, 0.6), (0.5, 1.6), (0.02, 0.68)):
    H, h = make(t0, t1, even=False)
    LHS = sum(h(g) + h(-g) for g in gammas).real
    pole = h(-0.5j).real
    triv = sum(h(1j*(2*n+0.5)).real for n in range(1, 400))
    prime = sum(Lam(n)/np.sqrt(n)*(H(np.log(n)) + H(-np.log(n))) for n in range(2, 80))
    print("   [%.2f, %.2f]   LHS - (pole - triv - prime) = %.1e"
          % (t0, t1, abs(LHS - (pole - triv - prime))))

print("\ntwo-sided hhat (the identity fails):")
for (t0, t1) in ((-0.9, 0.9), (-1.2, 1.2)):
    H, h = make(t0, t1, even=True)
    LHS = sum(h(g) + h(-g) for g in gammas).real
    pole = h(-0.5j).real
    prime = sum(Lam(n)/np.sqrt(n)*(H(np.log(n)) + H(-np.log(n))) for n in range(2, 80))
    keep = []
    for n in range(1, 400):
        v = h(1j*(2*n+0.5)).real
        if not np.isfinite(v) or abs(v) > 1e12: break
        keep.append(v)
    print("   [%.1f, %.1f]   trivial series: %d finite terms, then overflows (largest %.1e)"
          % (t0, t1, len(keep), max(keep) if keep else 0))
