#!/usr/bin/env python3
"""
Watching the first prime enter the arithmetic side of the Weil functional.

In the h-form of the explicit formula (verified separately to 1e-8 for one-sided hhat),

    sum_rho h(gamma_rho) = h(-i/2) - sum_{n>=1} h(i(2n+1/2))
                            - sum_n (Lambda(n)/sqrt n) [hhat(log n) + hhat(-log n)] ,

the prime sum is empty as long as hhat is supported in |t| < log 2.  Below that threshold
the whole functional is "archimedean": the pole at s=1 and the trivial zeros reproduce the
sum over the nontrivial zeros exactly.  Above it the prime 2 switches on.

This script sweeps the support [eps, T] of a one-sided smooth hhat and plots:
  (a) the discrepancy that appears if the prime term is omitted, |Z - (pole - triv)|,
  (b) the prime sum itself,
which coincide once T > log 2 and vanish below it; plus the residual of the full identity.

Run: python3 hurwitz_zeros_primeentry.py
"""
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

trapz = getattr(np, 'trapezoid', None) or np.trapz
HERE = __import__('os').path.dirname(__import__('os').path.abspath(__file__))
GAM = np.load(HERE + '/.pulse_gammas.npy'); GAM = GAM[GAM <= 600.0]
LOG2 = np.log(2.0)

EPS = 0.06                      # lower edge: hhat vanishes at t=0, so trivial sums converge

def build(T, n=1601):
    t = np.linspace(EPS, T, n)
    x = 2*(t-EPS)/(T-EPS) - 1
    hh = np.exp(-1/np.maximum(1-x**2, 1e-12))
    def hhat(tt):
        tt = np.asarray(tt, float); s = np.zeros_like(tt); m = (tt > EPS) & (tt < T)
        xx = 2*(tt[m]-EPS)/(T-EPS) - 1
        s[m] = np.exp(-1/np.maximum(1-xx**2, 1e-12))
        return s
    return t, hh, hhat

def Lam(n):
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23):
        if n % p == 0:
            m = n
            while m % p == 0: m //= p
            return np.log(p) if m == 1 else 0.0
    return 0.0

def pieces(T):
    t, hh, hhat = build(T)
    def h(r):
        r = np.atleast_1d(np.asarray(r, dtype=complex))
        return trapz(hh[None, :]*np.exp(1j*r[:, None]*t[None, :]), t, axis=1)
    Z = float(np.sum(2*np.real(h(GAM))))
    pole = float(np.real(h(-0.5j)[0]))
    triv = sum(float(np.real(h(1j*(2*n+0.5))[0])) for n in range(1, 900))
    prime = sum(Lam(n)/np.sqrt(n)*(float(hhat(np.log(n))) + float(hhat(-np.log(n))))
                for n in range(2, 60) if np.log(n) < T)
    return Z, pole, triv, prime

Ts = np.linspace(0.25, 1.40, 40)
Z = []; miss = []; pr = []; resid = []
for T in Ts:
    z, p, tr, q = pieces(T)
    Z.append(z); pr.append(q); miss.append(abs(z-(p-tr))); resid.append(abs(z-(p-tr-q)))

Z, pr, miss, resid = map(np.array, (Z, pr, miss, resid))
print("support T < log2: max |zero side - (pole - trivial)| = %.1e"
      % miss[Ts < LOG2].max())
print("support T > log2: max |missing - prime term|        = %.1e"
      % np.abs(miss[Ts > LOG2] - pr[Ts > LOG2]).max())
print("full identity residual over the sweep: max %.1e" % resid.max())

fig, axs = plt.subplots(1, 2, figsize=(10.4, 4.2), dpi=110)
ax = axs[0]
ax.semilogy(Ts, np.maximum(miss, 1e-16), 'o-', ms=3, color='tab:red',
            label='|zero side $-$ (pole $-$ trivial)|')
ax.semilogy(Ts, np.maximum(np.abs(pr), 1e-16), 's--', ms=3, color='tab:blue',
            label='prime sum')
ax.axvline(LOG2, color='k', ls=':', lw=1.1)
ax.text(LOG2+0.02, 1e-2, r'$T=\log 2$', fontsize=9)
ax.set_xlabel(r'support edge $T$ of $\hat h$')
ax.set_title('the first prime switches on at $T=\\log 2$', fontsize=9.5)
ax.legend(fontsize=7.5, frameon=False, loc='lower right')
ax.set_ylim(1e-15, 1e0)
ax = axs[1]
ax.semilogy(Ts, np.maximum(resid, 1e-16), 'o-', ms=3, color='tab:green')
ax.set_xlabel(r'$T$'); ax.set_title('residual of the full identity (with the prime term)', fontsize=9.5)
ax.set_ylim(1e-15, 1e-4)
ax.axvline(LOG2, color='k', ls=':', lw=1.1)
fig.tight_layout()
fig.savefig(HERE + '/hurwitz_zeros_primeentry.png')
print("wrote hurwitz_zeros_primeentry.png")
