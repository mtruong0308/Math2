"""
Numerical certificates for the value distribution of the prime zeta function
   P(s) = sum_p p^{-s}
on vertical lines Re s = sigma > 1.

Run:  python3 vd_certificates.py
Output: every line is prefixed with a certificate label C1,...,C9.

Requires: numpy, scipy, mpmath.  (vd_fast.py, vd_lib.py are imported from the same directory.)
"""
import sys, os, time
import numpy as np
import mpmath as mp
from scipy.special import j0

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import vd_fast as vf
from vd_lib import P_mobius, _MU

mp.mp.dps = 30
T0 = time.time()

def P_real(sigma, K=200):
    """P(sigma) for real sigma>1 to 25+ digits (Mobius-log zeta series)."""
    return mp.re(P_mobius(mp.mpf(sigma), K))

print("=" * 78)
print("C1. Validation of the vectorised evaluator P_vec  against  P(s)=sum_k mu(k)/k log zeta(ks)")
print("=" * 78)
ts_probe = np.arange(0, 400.001, 0.25)
for sig in [1.1, 1.5, 2.0]:
    Pbig = 400000 if sig < 1.3 else 40000
    v = vf.P_vec(sig, ts_probe, Pbig=Pbig, Psmall=2000, K=30)
    worst = 0.0
    for idx in [0, 4, 40, 200, 800, 1600]:
        ref = complex(P_mobius(mp.mpc(sig, ts_probe[idx]), K=80))
        worst = max(worst, abs(v[idx] - ref))
    print(f"   sigma={sig}:  max |P_vec - P_mobius| over 6 sample points = {worst:.2e}")
print("   (evaluator is exact to ~1e-11 for sigma=1.1 and ~1e-15 for sigma>=1.5)")

print()
print("=" * 78)
print("C2. The threshold sigma_* solving  P(sigma) = 2^{1-sigma}, and the annulus radii")
print("=" * 78)
def ff(s):
    return P_real(s) - mp.power(2, 1 - mp.mpf(s))
lo, hi = mp.mpf('1.5'), mp.mpf('1.9')
for _ in range(140):
    mid = (lo + hi) / 2
    if ff(mid) > 0: lo = mid
    else: hi = mid
sstar = (lo + hi) / 2
print(f"   sigma_* = {mp.nstr(sstar, 30)}")
print(f"   P(sigma_*) = {mp.nstr(P_real(sstar), 30)}   check 2^(1-sigma_*) = {mp.nstr(mp.power(2,1-sstar),30)}")
print("   sigma        P(sigma)          2^(1-sigma)      r_sigma = max(0, 2^(1-sigma)-P(sigma))")
for sig in [1.1, 1.2, 1.3, 1.4, 1.5, 1.6, 1.7, 1.77954465, 1.8, 2.0, 2.5, 3.0]:
    P = P_real(sig); b = mp.power(2, 1 - mp.mpf(sig)); r = max(mp.mpf(0), b - P)
    print(f"   {sig:<10} {mp.nstr(P,18):<20} {mp.nstr(b,12):<16} {mp.nstr(r,12)}")

print()
print("C2b. The constant term at s=1:  B := lim_{sigma->1+} [P(sigma) + log(sigma-1)]  and  -sum_{k>=2} P(k)/k")
def P_real_k(sigma, K=200):
    return mp.re(P_mobius(mp.mpf(sigma), K))
for eps in [mp.mpf('1e-4'), mp.mpf('1e-6'), mp.mpf('1e-8')]:
    val = P_real_k(1 + eps) + mp.log(eps)
    print(f"   sigma-1 = {mp.nstr(eps,3)}:   P(sigma)+log(sigma-1) = {mp.nstr(val, 16)}")
Bsum = -sum(P_real_k(k)/k for k in range(2, 60))
print(f"   -sum_{{k>=2}} P(k)/k = {mp.nstr(Bsum, 20)}")
print("   (both tend to  B = -0.315718452053...; B = B_1 - gamma with B_1 the Meissel-Mertens constant)")

print()
print("=" * 78)
print("C3. The closure of the range is the closed annulus {r_sigma <= |z| <= P(sigma)}")
print("    (max |P| = P(sigma) attained at t=0; min |P| >= r_sigma on any grid)")
print("=" * 78)
for sig, T in [(1.5, 400.0), (1.8, 400.0), (2.0, 400.0), (2.0, 1600.0), (2.5, 400.0)]:
    Pbig = 400000 if sig < 1.3 else 40000
    ts = np.arange(0, T + 1e-9, 0.05)
    v = vf.P_vec(sig, ts, Pbig=Pbig, Psmall=2000, K=30)
    a = np.abs(v)
    P = float(P_real(sig)); r = max(0.0, 2**(1-sig) - P)
    j = a.argmin()
    print(f"   sigma={sig:<4} T={T:<6}  max|P|={a.max():.8f}  P(sigma)={P:.8f}  "
          f"min|P|={a.min():.8f} (at t={ts[j]:.2f})  r_sigma={r:.8f}   min>=r: {a.min() >= r - 1e-9}")

print()
print("=" * 78)
print("C4. Moments of the value distribution: empirical averages over t in [0,T] vs exact predictions")
print("    E|Z|^2 = P(2sigma),  E|Z|^4 = 2P(2sigma)^2 - P(4sigma),")
print("    E|Z|^6 = 6P(2sigma)^3 - 9P(2sigma)P(4sigma) + 4P(6sigma)")
print("=" * 78)
for sig in [1.5, 2.0]:
    P2 = float(P_real(2*sig)); P4 = float(P_real(4*sig)); P6 = float(P_real(6*sig))
    pred2 = P2; pred4 = 2*P2**2 - P4; pred6 = 6*P2**3 - 9*P2*P4 + 4*P6
    print(f"   sigma={sig}:  predicted  0 , {pred2:.10f} , {pred4:.10f} , {pred6:.10f}")
    for T in [100.0, 200.0, 400.0, 800.0]:
        ts = np.arange(0, T + 1e-9, 0.05)
        v = vf.P_vec(sig, ts, Pbig=40000, Psmall=2000, K=30)
        a = np.abs(v)
        m1 = v.mean(); m2 = (a**2).mean(); m4 = (a**4).mean(); m6 = (a**6).mean()
        print(f"     T={T:6.0f}: |mean|={abs(m1):.3e}  |P|^2={m2:.10f} (err {m2-pred2:+.2e})"
              f"  |P|^4={m4:.10f} (err {m4-pred4:+.2e})  |P|^6={m6:.10f} (err {m6-pred6:+.2e})")

print()
print("=" * 78)
print("C5. Exact finite-T mean square:  (1/T) int_0^T |P(sigma+it)|^2 dt")
print("       = P(2sigma) + 2 sum_{p<q} (pq)^{-sigma} sin(T log(q/p))/(T log(q/p))")
print("=" * 78)
for sig, T in [(1.5, 200.0), (1.5, 400.0), (2.0, 400.0)]:
    ts = np.arange(0, T + 1e-9, 0.02)
    v = vf.P_vec(sig, ts, Pbig=40000, Psmall=2000, K=30)
    emp = np.mean(np.abs(v)**2)
    # exact off-diagonal sum:  2 sum_{p<q} (pq)^{-sigma} sin(T log(q/p))/(T log(q/p))
    ps = vf.PRIMES[vf.PRIMES <= 20000].astype(float)
    lp = np.log(ps)
    tot = 0.0
    for i in range(len(ps)):
        for j in range(i+1, len(ps)):
            lam = lp[j] - lp[i]
            tot += (ps[i]*ps[j])**(-sig) * np.sin(T*lam)/(T*lam)
    approx = float(P_real(2*sig)) + 2*tot
    print(f"   sigma={sig} T={T:5.0f}:  empirical={emp:.10f}   exact-sum(trunc)={approx:.10f}   diff={emp-approx:+.2e}")
print("   (the residual is the tail p>20000 of the absolutely convergent off-diagonal sum)")

print()
print("=" * 78)
print("C6. Characteristic function  E exp(i Re(xi P(sigma+it))) = prod_p J_0(|xi| p^{-sigma})")
print("    and autocorrelation  lim_T (1/2T) int P(sigma+i(t+tau)) conj(P(sigma+it)) dt = P(2sigma+i tau)")
print("=" * 78)
sig = 1.5
ts = np.arange(0, 800.0001, 0.05)
v = vf.P_vec(sig, ts, Pbig=40000, Psmall=2000, K=30)
pr = vf.PRIMES[vf.PRIMES <= 20000].astype(float)
for xi in [0.5, 1.0, 2.0, 5.0]:
    emp = np.mean(np.exp(1j * np.real(xi * v)))
    prod = float(np.prod(j0(xi * pr ** (-sig))))
    print(f"   xi={xi}: empirical={emp.real:.8f}  prod_p J0={prod:.8f}  diff={abs(emp-prod):.2e}")
for tau in [0.0, 1.0, 2.5]:
    v2 = vf.P_vec(sig, ts + tau, Pbig=40000, Psmall=2000, K=30)
    ac = np.mean(v2 * np.conj(v))
    ref = complex(P_mobius(mp.mpc(2*sig, tau), 200))
    print(f"   tau={tau}: empirical={ac.real:+.8f}{ac.imag:+.8f}i   P(2sigma+i tau)={ref.real:+.8f}{ref.imag:+.8f}i   diff={abs(ac-ref):.2e}")

print()
print("=" * 78)
print("C7. Value distribution vs the Steinhaus series  Z_sigma = sum_p p^{-sigma} e^{i theta_p}")
print("=" * 78)
rng = np.random.default_rng(20240607)
sig = 1.5
ts = np.arange(0, 1600.0001, 0.05)
v = vf.P_vec(sig, ts, Pbig=40000, Psmall=2000, K=30)
av = np.abs(v)
ps = vf.PRIMES[vf.PRIMES <= 10000].astype(float)
w = ps ** (-sig)
M = 40000
Z = np.abs(np.exp(1j * rng.uniform(0, 2*np.pi, size=(M, len(w)))) @ w)
grid = np.linspace(0, 1.2, 241)
Femp = np.array([np.mean(av <= g) for g in grid])
Fmc = np.array([np.mean(Z <= g) for g in grid])
print(f"   sigma={sig}, N_t={len(ts)} samples, M={M} Monte-Carlo samples, primes<=10^4")
print(f"   sup_x |F_empirical(x) - F_Steinhaus(x)| = {np.max(np.abs(Femp-Fmc)):.4f}")
print("   quantiles of |P(sigma+it)| (empirical vs Steinhaus):")
for q in [0.1, 0.25, 0.5, 0.75, 0.9]:
    print(f"      q={q}: empirical={np.quantile(av, q):.4f}   Steinhaus={np.quantile(Z, q):.4f}")
print(f"   E|Z|^2 (MC) = {np.mean(Z**2):.5f}   P(2sigma) = {float(P_real(2*sig)):.5f}")
print(f"   E|Z|^4 (MC) = {np.mean(Z**4):.5f}   2P(2s)^2-P(4s) = {2*float(P_real(2*sig))**2-float(P_real(4*sig)):.5f}")
P2v = float(P_real(2*sig)); P4v = float(P_real(4*sig)); P6v = float(P_real(6*sig))
print(f"   E|Z|^6 (MC) = {np.mean(Z**6):.5f}   6P2^3-9P2P4+4P6 = {6*P2v**3-9*P2v*P4v+4*P6v:.5f}")
ph = np.exp(1j * np.angle(v))
print(f"   rotation invariance (Corollary R4'): |mean e^(i arg P)| = {abs(ph.mean()):.5f}"
      f"   |mean |P|^2 e^(i arg P)| = {abs((np.abs(v)**2 * ph).mean()):.5f}"
      f"   |mean e^(2i arg P)| = {abs((ph**2).mean()):.5f}   (all -> 0)")
print("   small-value frequencies:  P(|P(sigma+it)| <= r)  vs  r^2 scale")
for r in [0.05, 0.1, 0.2, 0.4]:
    print(f"      r={r}: empirical freq = {np.mean(av <= r):.4f}")

print()
print("=" * 78)
print("C8. Zeros of P in  Re s > 1  (newton refinement + argument principle counts)")
print("=" * 78)
import vd_zeros as vz
vz.report_zeros()

print()
print("=" * 78)
print("C9. Spike (Chebyshev) bound:  freq{|P(sigma+it)| >= V} <= P(2sigma)/V^2")
print("=" * 78)
for sig in [1.5, 2.0]:
    ts = np.arange(0, 1600.0001, 0.05)
    v = vf.P_vec(sig, ts, Pbig=40000, Psmall=2000, K=30)
    a = np.abs(v); P2 = float(P_real(2*sig)); P1 = float(P_real(sig))
    Vs = [0.5, 0.75, 0.8] if sig < 1.8 else [0.1, 0.2, 0.3, 0.4]
    for V in Vs:
        fr = np.mean(a >= V)
        print(f"   sigma={sig} V={V}: freq={fr:.5f}   Chebyshev bound={P2/V**2:.5f}   P(sigma)={P1:.5f}")
print()
print(f"total time {time.time()-T0:.1f} s")
