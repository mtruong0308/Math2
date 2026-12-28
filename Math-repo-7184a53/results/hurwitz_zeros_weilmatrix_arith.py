#!/usr/bin/env python3
"""
The Weil matrix built from the PRIME side, using the completed (xi) explicit formula.

Completed formula, for h even and ENTIRE with h(r) = int hhat(t) e^{i r t} dt:

  (STAR)  sum_rho h(gamma_rho) = (1/2pi) int_R h(r)[Re psi(1/4+i r/2) - log pi] dr
                                 + h(i/2) + h(-i/2)
                                 - sum_{n>=2} (Lambda(n)/sqrt n)[hhat(log n)+hhat(-log n)]

with gamma_rho = (rho-1/2)/i.  The trivial zeros are absorbed in the digamma term, so no
divergent series appears even when hhat straddles t = 0.

THE THREE NUMERICAL DEFECTS OF THE FIRST VERSION OF THIS SCRIPT (now fixed).

(1) POLE TERM.  The entries are built from an orthonormal basis {phi_k} of L^2([-1,1]),

      h_kl(r) = ghat_k(1/2+i r) conj(ghat_l(1/2+i r)),    ghat_k(s) = int phi_k(u) e^{s u} du,

    which on the real axis is shorthand for the ENTIRE function h_kl(z) = ghat_k(1/2+iz)
    ghat_l(1/2-iz).  At z = +-i/2 the factors sit at 0 and 1 and do NOT recombine into moduli:

      h_kl(i/2) = ghat_k(0) ghat_l(1),    h_kl(-i/2) = ghat_k(1) ghat_l(0).

    The old code used |ghat_k(0)|^2 + |ghat_l(1)|^2, which is off by
    (|ghat_k(0)|-|ghat_k(1)|)^2 per diagonal entry (~4.6e-1 for k=1 on this basis) and does not
    even vanish when it should: ghat_k(0)=0 for even k, so the true pole term is 0 there, while
    the old one gave 4.6e-1.

(2) BASIS.  The old "orthonormalisation" multiplied by an extra sqrt(w) before the eigen-
    decomposition and never undid it, so every column had int Phi_j^2 = du = 1/600 instead of 1
    (and, the Gram matrix being the identity to 1e-14, eigh returned an arbitrary orthogonal
    mixture).  The entries were therefore 2.8e-6 of their intended size and mixed; the printed
    "agreement" 6.07e-4 was larger than the entries themselves.  Here phi_k(u) = sin(k pi (u+1)/2)
    is used analytically: int_{-1}^{1} phi_k phi_l du = delta_kl.

(3) QUADRATURE.  A 2201-point trapezoid on [-220,220] (spacing 0.2) cannot resolve
    Re psi(1/4+ir/2), whose nearest singularities sit at Im r = +-1/2.  Here the archimedean
    integral is a trapezoid of spacing 0.05 out to R = 8000 with the asymptotic digamma beyond
    r = 60; the remaining tail is O(1e-9) for k,l <= 8 and is the quoted floor.

Result: max |zero side - prime side| falls from 6.07e-4 to ~1e-9, and the prime-side matrix is
positive semidefinite (lowest eigenvalue ~ 1e-12, i.e. zero within the error).

Run: python3 hurwitz_zeros_weilmatrix_arith.py
"""
import numpy as np, mpmath as mp, os
mp.mp.dps = 25
HERE = os.path.dirname(os.path.abspath(__file__))

T, NB, R, STEP = 1.0, 8, 8000.0, 0.05

# zeros of zeta: the big cache if it exists, else the small one
for cand in ('.pulse_gammas_big.npy', '.pulse_gammas.npy'):
    p = os.path.join(HERE, cand)
    if os.path.exists(p):
        GAM = np.load(p); ZCACHE = cand; break
GAM = GAM[GAM <= 6000.0]
print("zeros: %d from %s, gamma_max = %.1f" % (len(GAM), ZCACHE, GAM.max()))

# ---------------- exact ghat for phi_k = sin(k pi (u+1)/2) --------------
def ghat(k, s):
    s = np.asarray(s, dtype=complex); b = k*np.pi
    return 2*np.exp(-s)*b*(1 - (-1)**k*np.exp(2*s))/(4*s*s + b*b)
def ghat_mp(k, s):
    s = mp.mpmathify(s); b = k*mp.pi
    return 2*mp.exp(-s)*b*(1-(-1)**k*mp.exp(2*s))/(4*s*s + b*b)
for k in (1, 2, 5, 8):
    for s in (0, mp.mpf(1)/2, 1, mp.mpc(1)/2, mp.mpc('0.5', '2.5')):
        q = mp.quad(lambda u: mp.sin(k*mp.pi*(u+1)/2)*mp.exp(s*u), [-1, 1])
        assert abs(q - ghat_mp(k, s)) < 1e-18, (k, s, q, ghat_mp(k, s))
print("closed form ghat_k(s) verified against quadrature")

def F(k, x):
    x = mp.mathify_ = mp.mpmathify(x)
    return mp.sin(k*mp.pi*(x+1)/2)*mp.exp(x/2) if abs(x) <= 1 else mp.mpf(0)
def hhat(k, l, t):
    t = mp.mpmathify(t); a, b = max(-1, -1-t), min(1, 1-t)
    if b <= a: return mp.mpf(0)
    return mp.quad(lambda v: F(k, v+t)*F(l, v), [a, (a+b)/2, b])

# ---------------- archimedean integral, whole matrix at once ------------
_r = np.arange(-60.0, 60.0 + 1e-9, STEP)
PSI = np.array([float(mp.re(mp.digamma(mp.mpf(1)/4 + mp.mpf(x)*mp.j/2))) - float(np.log(np.pi))
                for x in _r])
def psi_asym(r):
    z = 0.25 + 0.5j*r; B = [1./12, -1./120, 1./252, -1./240, 1./132]
    out = np.log(z) - 1/(2*z)
    # B already holds the coefficients B_{2n}/(2n) of the digamma asymptotic;
    # dividing by 2n again was the bug (error 1/(24 z^2), ~4e-7 at r = 1000).
    for n, b in enumerate(B, 1): out = out - b*z**(-2*n)
    return out.real - np.log(np.pi)

K = np.arange(1, NB+1)
M_arch = np.zeros((NB, NB), dtype=complex)
n_r = int(R/STEP)
for j in range(-n_r, n_r+1):
    r = j*STEP
    s1 = 0.5 + 1j*r; s2 = 0.5 - 1j*r
    g = ghat(K, s1); gc = ghat(K, s2)
    wt = (PSI[j + 1200] if abs(r) <= 60 else psi_asym(np.array([r]))[0])
    if j in (-n_r, n_r): wt *= 0.5
    M_arch += np.outer(g, gc)*wt*STEP
M_arch /= 2*np.pi

# ---------------- pole term (the fix) ----------------------------------
g0 = np.array([complex(ghat_mp(k, 0)) for k in K])
g1 = np.array([complex(ghat_mp(k, 1)) for k in K])
M_pole = np.outer(g0, g1) + np.outer(g1, g0)
print("pole matrix real symmetric; max |imag| = %.1e; zero rows/cols at even k (g0_even=0)"
      % np.abs(M_pole.imag).max())

# ---------------- prime term ------------------------------------------
nmax = int(np.ceil(np.exp(2*T)))
def Lambda(n):
    for p in range(2, n+1):
        if n % p == 0:
            q = n
            while q % p == 0: q //= p
            return np.log(p) if q == 1 else 0.0
    return 0.0
M_prime = np.zeros((NB, NB))
for n in range(2, nmax+1):
    L = Lambda(n)
    if L == 0: continue
    t = mp.log(n)
    for i in K:
        for j in K:
            M_prime[i-1, j-1] += L/mp.sqrt(n)*(hhat(i, j, t) + hhat(i, j, -t))
M_prime = M_prime.real
print("prime terms used: n =", [n for n in range(2, nmax+1) if Lambda(n) > 0])

# ---------------- zero side + density tail -----------------------------
M_zero = np.zeros((NB, NB), dtype=complex)
for gam in GAM:
    s = 0.5 + 1j*gam
    g = ghat(K, s); gc = ghat(K, 0.5 - 1j*gam)
    M_zero += 2*np.real(np.outer(g, gc))
# tail: 2 Re int_{T0}^{inf} h_kl(t) dN(t), dN = log(t/2pi)/(2pi) dt
T0 = GAM.max(); TT = np.arange(T0, 60000.0, STEP)
dens = np.log(TT/(2*np.pi))/(2*np.pi)
M_tail = np.zeros((NB, NB))
g_ = np.array([ghat(k, 0.5 + 1j*TT) for k in K])
gc_ = np.array([ghat(k, 0.5 - 1j*TT) for k in K])
for i in K:
    for j in K:
        M_tail[i-1, j-1] = 2*np.trapezoid((g_[i-1]*gc_[j-1]).real*dens, TT)
M_zero = M_zero + M_tail

M_arith = M_arch.real + M_pole.real - M_prime
D = np.abs(M_zero - M_arith)
print("\nmax |zero side - prime side| = %.2e   (rms %.2e, median %.2e)"
      % (D.max(), np.sqrt((D**2).mean()), np.median(D)))
print("largest entry %.3e ; relative agreement %.1e" % (np.abs(M_zero).max(), D.max()/np.abs(M_zero).max()))
np.save(os.path.join(HERE, '.weilmatrix_arith.npy'), M_arith)
np.save(os.path.join(HERE, '.weilmatrix_zero.npy'), M_zero.real)

M = 0.5*(M_arith + M_arith.T)
ev = np.linalg.eigvalsh(M)
print("\neigenvalues of the prime-side matrix (lowest 6): " + ", ".join("%+.3e" % e for e in ev[:6]))
print("negative eigenvalues (threshold -1e-9*max|ev|): %d"
      % int((ev < -1e-9*np.abs(ev).max()).sum()))
