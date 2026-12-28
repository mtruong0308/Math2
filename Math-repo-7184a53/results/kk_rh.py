"""
The prime tower and the classical Riemann hypothesis.

The KK tower summed over primes needs P(s) = sum_p p^{-s} continued to
s = -D/2 (s = -3 for D = 6).  This script maps the analytic structure of P and
locates where RH sits relative to that requirement.

Representations (Re s > 1):
   (Mobius)  P(s) = sum_k mu(k)/k log zeta(k s)
   (prime)   P(s) = sum_p p^{-s}

Run: python3 results/kk_rh.py
"""
import numpy as np
import mpmath as mp

mp.mp.dps = 25
pi = mp.pi
FAIL = []

def chk(name, val, ref, tol):
    err = abs(val-ref)/max(abs(ref), mp.mpf(1))
    ok = err < tol
    if not ok: FAIL.append(name)
    print(f"  {name}\n      {mp.nstr(val,18)}  vs  {mp.nstr(ref,18)}   err {mp.nstr(err,3):>9}"
          f"  {'OK' if ok else '*** FAIL ***'}")

# ---- Mobius numbers
NB = 400
mu = [0]*(NB+1); mu[1] = 1
pr = []; comp = [False]*(NB+1)
for i in range(2, NB+1):
    if not comp[i]: pr.append(i); mu[i] = -1
    for q in pr:
        if i*q > NB: break
        comp[i*q] = True
        if i % q == 0: mu[i*q] = 0; break
        mu[i*q] = -mu[i]

def Llog(z):
    """the CONTINUOUS branch of log along the positive real axis.
       zeta(s) < 0 on (0,1) but has no zero there, so Log zeta is real there;
       the principal branch would add a spurious i*pi.  (This trap actually fired.)"""
    if mp.im(z) == 0:          # real z: continuous branch is real (zeta has no zero on (0,inf))
        return mp.log(abs(z))
    return mp.log(z)

def P_mobius(s, K=NB):
    s = mp.mpc(s)
    return mp.fsum([mp.mpf(mu[k])/k*Llog(mp.zeta(k*s)) for k in range(1, K+1)])

# ---- primes up to NP as a numpy array, for the direct sum
NP = 50_000_000
_sv = np.ones(NP+1, dtype=bool); _sv[:2] = False
for i in range(2, int(NP**0.5)+1):
    if _sv[i]: _sv[i*i::i] = False
PR = np.nonzero(_sv)[0].astype(np.float64)
del _sv

def P_prime(s):
    """direct prime sum + exact density tail  int_N^inf x^-s dx/log x = E_1((s-1)log N)"""
    s = mp.mpc(s)
    z = complex(s)
    tot = np.sum(PR**(-z))                      # complex128
    tail = mp.e1((s-1)*mp.log(NP))
    return mp.mpf(tot.real) + mp.mpc(0, tot.imag) + tail

print("="*78)
print("1.  two exact representations agree for Re s > 1")
print("="*78)
for sv in ('2', '1.5', '1.2'):
    ss = mp.mpf(sv)
    chk(f"s = {sv}", P_mobius(ss), P_prime(ss), mp.mpf('2e-6'))
print(f"  ({len(PR)} primes to {NP:.0e}; the residual is the PNT error in the tail)")

print()
print("="*78)
print("2.  THE STRIP 1/2 < Re s < 1:  the Mobius series converges, and P is")
print("    computable there.  Its convergence IS the RH-conditional statement.")
print("="*78)
for sv in ('0.9', '0.75', '0.6'):
    ss = mp.mpf(sv)
    v50, v400 = P_mobius(ss, 50), P_mobius(ss, 400)
    print(f"   s={sv}: P(s) = {mp.nstr(v400,18)}    |K=50 - K=400| = {mp.nstr(abs(v50-v400),3)}")
sv = mp.mpc('0.65', '12')
print(f"   s=0.65+12i: P(s) = {mp.nstr(P_mobius(sv),18)}")
print("   (terms decay like 2^(-k Re s), so the series is fast; it converges iff")
print("    zeta has no zero in the strip, i.e. iff RH holds.  There is no independent")
print("    numerical route here - the prime sum diverges for Re s < 1.)")

print()
print("="*78)
print("3.  THE EDGE:  P has a pole at s = 1/2 from zeta(2s)")
print("    mu(2)/2 * log zeta(2s) ~ (+1/2) log(s - 1/2)")
print("="*78)
for dv in ('1e-2', '1e-4', '1e-6'):
    d = mp.mpf(dv); s = mp.mpf('0.5')+d
    print(f"   s-1/2={dv}: P - (1/2)log(s-1/2) = {mp.nstr(P_mobius(s) - mp.mpf('0.5')*mp.log(d),18)}")

print()
print("   As s -> 1+:  P(s) + log(s-1) -> c  (the constant of the prime zeta at its pole)")
for dv in ('1e-3', '1e-5', '1e-7'):
    d = mp.mpf(dv)
    print(f"      s-1={dv}: P + log(s-1) = {mp.nstr(P_mobius(1+d) + mp.log(d),18)}")
print("      reference  c = -0.3157184520538901")
print("   On the REAL axis of the strip P is real (zeta has no zero on (0,inf)):")
for sv in ('0.9','0.75','0.6'):
    print(f"      P({sv}) = {mp.nstr(P_mobius(mp.mpf(sv)),18)}")

print()
print("="*78)
print("4.  THE FIRST ZERO:  log singularity of P at rho_1, on the critical line")
print("="*78)
r1 = mp.zetazero(1)
print(f"   rho_1 = {mp.nstr(mp.re(r1),14)} + {mp.nstr(mp.im(r1),14)} i")
for dv in ('1e-1', '1e-2', '1e-3', '1e-4'):
    d = mp.mpf(dv); s = mp.mpc(mp.mpf('0.5')+d, mp.im(r1))
    v = P_mobius(s)
    print(f"   sigma-1/2={dv}: Re P = {mp.nstr(mp.re(v),14):>18}"
          f"   P - log(s-rho_1) = {mp.nstr(v-mp.log(d),18)}")

print()
print("="*78)
print("5.  BELOW Re s = 0, WHERE THE PHYSICS LIVES (s = -3 for D = 6):")
print("="*78)
s = mp.mpf(-3)
print("   the k=2 term is log zeta(-6) = log 0 = -infinity, since zeta(-2n) = 0:")
for k in (1, 2, 3, 4, 6):
    arg = int(k*s)
    z = mp.zeta(arg)
    tag = "zeta = 0  -> term = -inf" if abs(z) < mp.mpf('1e-20') else f"|term| = {mp.nstr(abs(mp.mpf(mu[k])/k*mp.log(abs(z))),10)}"
    print(f"      k={k:>2}: zeta({arg:>4}) = {mp.nstr(z,10):>16}   {tag}")
print("   and for the k odd, the terms grow: |zeta(-x)| ~ 2(2 pi)^-x Gamma(x).")
print("   |zeta(-x)| ~ 2(2 pi)^{-x} Gamma(x): factorial growth, no continuation.")
print("   RH says nothing about this region; the boundary at Re s = 0 is independent of it.")

print()
print("="*78)
print("FAILURES:", FAIL if FAIL else "none")
print("="*78)
