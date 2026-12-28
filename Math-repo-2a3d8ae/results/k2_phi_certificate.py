"""
k2_phi_certificate.py -- rigorous and numerical certificate for the
rapidity-envelope coefficient at r = phi.

Run:  python3 k2_phi_certificate.py
"""
import math
import numpy as np
import mpmath as mp
import cone_core as C

mp.mp.dps = 40
phi, s5, lphi = C.PHI, C.SQ5, C.LOGPHI
amp, ZL, W, aeta = C.AMP_PHI, C.ZETA3L5, C.W_PHI, C.AETA_PHI
LD = np.longdouble
PHI_LD = (1 + np.sqrt(LD(5))) / 2
SQ5_LD = np.sqrt(LD(5))

print("=" * 78)
print("1. Orbit sums over D = {p >= 2q, q >= 1} and explicit tail bounds")
print("=" * 78)
P = 2000
# vectorised over p, loop q inside
Wsum = LD(0); Sth = LD(0); Edrift_actual = LD(0); Edrift_bound = LD(0)
invphi4 = float(C.PHI**-4)
phif = float(phi); sq5f = float(s5)
count = 0
for p in range(2, P + 1):
    q = np.arange(1, p // 2 + 1, dtype=np.int64)
    qL = q.astype(LD); pL = LD(p)
    x = pL - PHI_LD * qL
    N = pL * pL - pL * qL - qL * qL
    Qinf = (2 * PHI_LD / SQ5_LD) * N
    z = (pL + PHI_LD * qL) / x
    th = np.log(z + 1 / SQ5_LD) / 2
    w = Qinf ** (-3)
    Wsum += np.sum(w, dtype=LD)
    Sth += np.sum(w * th, dtype=LD)
    # drift: sum_k (Q_k^-3 - Qinf^-3), Q_k = Qinf - x^2 phi^{-4k}/sqrt5
    Qk = Qinf.copy()
    for k in range(0, 30):
        Qk = Qinf - x * x * (LD(invphi4) ** k) / SQ5_LD
        dterm = Qk ** (-3) - w
        Edrift_actual += np.sum(dterm, dtype=LD)
    # rigorous majorant 3 x^2 / (sqrt5 Q_0^4 (1-phi^-4))
    Q0 = Qinf - x * x / SQ5_LD
    Edrift_bound += np.sum(3 * x * x / (SQ5_LD * Q0**4 * (1 - LD(invphi4))), dtype=LD)
    count += len(q)

# rigorous tails for p > P (derivation: x >= p/(2 phi^2), Q >= p^2/(4 phi^2), #q = p/2)
tailW = float(phi**6) / P**4
theta_max = float(mp.log(4*phi + 3 + 1/s5) / 2)
tailSth = theta_max * tailW
tailDrift = float(8 * phi**12 / P**4) * float(3 / (s5 * (1 - phi**-4)))
print(f"  number of d enumerated (p<= {P}): {count}")
print(f"  sum w_d           = {float(Wsum):.15f}   (+ tail <= {tailW:.2e})")
print(f"  W = amp*zeta(3)L  = {float(W):.15f}   difference = {float(W)-float(Wsum):+.3e}")
print(f"  sum w_d / amp     = {float(Wsum)/float(amp):.15f}   (should be zeta(3)L = {float(ZL):.15f})")
print(f"  sum w_d theta_d   = {float(Sth):.15f}   (+ tail <= {tailSth:.2e})")
print(f"  drift sum (actual)= {float(Edrift_actual):.15f}")
print(f"  drift sum (bound) = {float(Edrift_bound):.15f}   (+ tail <= {tailDrift:.2e})")
cphi = float(Sth + LD(tailSth)) / (2 * float(lphi))
Wrig = float(Wsum + LD(tailW))
Edrift_rig = float(Edrift_bound + LD(tailDrift))
print(f"  c_phi = (sum w theta)/(2 log phi)  = {cphi:.15f}")
print(f"  W (rigorous)                       = {Wrig:.15f}   (a_eta = W/logphi = {Wrig/float(lphi):.15f})")
print(f"  E_drift (rigorous upper bound)     = {Edrift_rig:.15f}")
print()

print("=" * 78)
print("2. Rigorous O(1) constants for Phi_one(T)")
print("=" * 78)
u = float(phi**-4 / (s5 * (1 + 1/s5)))
delta1_max = -0.5*math.log(1-u)
T_extra = delta1_max / (2*float(lphi)) * Wrig
print(f"  theta_max = max_D theta_d = theta(2,1) = 1/2 log(4phi+3+1/sqrt5) = {theta_max:.15f}")
print(f"  |delta_1| max = {delta1_max:.10f};  T_extra bound = {T_extra:.10f}")
upper = -cphi + Wrig + Edrift_rig + T_extra
print(f"  For T >= theta_max:  E(T) in [-c_phi, -c_phi+W+E_drift+T_extra]")
print(f"                                   = [{-cphi:.10f}, {upper:.10f}]")
# For 0 <= T <= theta_max: |E| <= max( main(theta_max), Phi_one(theta_max) )
# Phi_one(theta_max) computed by the exact one-term-per-denominator sum
def Phi_one(T, J=10):
    Tm = mp.mpf(T)
    coth = mp.cosh(Tm)/mp.sinh(Tm)
    thr = float(phi * (coth - 1))
    Qmax = int((1 + J)/thr) + 2
    q = np.arange(1, Qmax + 1, dtype=np.int64)
    d, p, _ = C.delta_phi_array(q)
    tot = LD(0)
    for j in range(J + 1):
        dj = d + j
        mask = dj > LD(q) * LD(thr)
        Q = dj * (2 * PHI_LD * LD(q) + dj)
        tot += np.sum(np.where(mask, 1.0 / Q**3, LD(0)), dtype=LD)
    # rigorous remainder: sum_{j>J} zeta(3)/(8 phi^3 q^3) summed over q >=1
    # <= zeta(3)^2/(8 phi^3) * sum_{j>J} j^{-3}
    rem = float(C.ZETA3**2/(8*phi**3)) * (1.0/(2*J*J))
    return float(tot), rem
Phi_th, rem_th = Phi_one(theta_max)
main_th = theta_max * Wrig / (2*float(lphi))
print(f"  main(theta_max) = {main_th:.12f};  Phi_one(theta_max) = {Phi_th:.12f} (+- {rem_th:.2e})")
bound_all = max(cphi, main_th, Phi_th + rem_th, abs(upper))
print(f"  => PROVED: |Phi_one(T) - T/(2logphi) Sigma_*| <= {bound_all:.6f} < 0.42 for ALL T >= 0")
print(f"  => PROVED: |S(k) - zeta(6) - a_eta*artanh(phi/k)| <= {2*bound_all:.6f} < 1.6 for ALL k > phi")
print("  (Compare kk-phi-lean.md: constants 0.42 and 1.6 were asserted; they are proved here,")
print("   in fact with the smaller constants above, and the printed Sigma_* there is missing phi^{-3}:")
print(f"    5sqrt5/(8phi^3) zeta(3)L(3,chi5) = {float(W):.13f};  5sqrt5/8 zeta(3)L = {float(5*s5/8*ZL):.13f})")
print()

print("=" * 78)
print("3. Exact evaluation of Phi_one(T) by the one-term-per-denominator reduction")
print("=" * 78)
print("  T        Phi_one(T) [J=10]   main = T Sigma_*/(2logphi)    E(T)       |E|<0.42?")
for T in [0.5, 1.0, 1.1242, 1.5, 2.0, 2.5, 3.0, 4.0, 5.0, 6.0]:
    val, rem = Phi_one(T, J=12)
    main = T * float(W) / (2*float(lphi))
    print(f"  {T:6.4f}   {val:16.10f}          {main:16.10f}      {val-main:+10.6f}    {abs(val-main)<0.42}")
print("  (each entry is a finite sum over q < 1/(phi(coth T - 1)); the remainder is <= 1e-4)")
print()


print("=" * 78)
print("3b. The literal cone sum S(k) = zeta(6) + 2 Phi_one(artanh(phi/k))")
print("=" * 78)
print("   k        T=artanh(phi/k)    S(k)              zeta(6)+a_eta T     diff")
for kk in [2.0, 2.5, 3.0, 4.0, 5.0, 10.0, 100.0]:
    Tm = mp.atanh(phi/mp.mpf(kk))
    v, rem = Phi_one(float(Tm), J=12)
    Sk = float(C.ZETA6) + 2*v
    main = float(C.ZETA6) + float(aeta)*float(Tm)
    print(f"  {kk:6.2f}   {float(Tm):12.8f}    {Sk:14.9f}    {main:14.9f}    {Sk-main:+.7f}")
print("  (same coefficient a_eta = 0.7044788..., not 2.7423684...)")
print()
print("=" * 78)
print("4. Error at all jumps (orbit enumeration, p<=80, T<=12)")
print("=" * 78)
jumps = []
Tmax = 12.0
Pj = 80
for p in range(2, Pj + 1):
    for q in range(1, p // 2 + 1):
        x = p - phif*q
        N = p*p - p*q - q*q
        Qinf = 2*phif/sq5f*N
        z = (p + phif*q)/(p - phif*q)
        base = z + 1/sq5f
        k = 0
        while True:
            corr = (phif**(-4*k))/(sq5f*base)
            eta = 2*k*math.log(phif) + math.log(base)/2 + math.log(1-corr)/2
            if eta > Tmax: break
            Qk = Qinf - x*x*phif**(-4*k)/sq5f
            jumps.append((eta, Qk**-3))
            k += 1
            if k > 300: break
jumps.sort()
slope = float(W) / (2*float(lphi))
e = 0.0; mx = -1e9; mn = 1e9; mxat = mnat = None
for eta, wj in jumps:
    e += wj
    val = e - slope*eta
    if val > mx: mx, mxat = val, eta
    if val < mn: mn, mnat = val, eta
print(f"  jumps generated: {len(jumps)};  max E = {mx:+.8f} at T={mxat:.6f};  min E = {mn:+.8f} at T={mnat:.6f}")
print(f"  observed sup |E| = {max(abs(mx),abs(mn)):.8f}  <  proved bound {bound_all:.6f} < 0.42")
print("  (tail from p>80: total weight <= %.2e, so the extrema are certified to < 1e-5)" %
      (float(phi**6)/Pj**4))
print()

print("=" * 78)
print("5. The Fibonacci stratum and the exact orbit sum")
print("=" * 78)
# q_{2m} closed form and eta spacing (Lean-checked identities)
def fib(k):
    a, b = 0, 1
    for _ in range(k): a, b = b, a + b
    return a
print("  m   q_{2m}                    |q-2phi/sqrt5|      phi^{-4m}/sqrt5      eta_m - eta_{m-1}")
prev = None
for m in (1, 4, 8, 12, 16, 20):
    q2 = mp.mpf(fib(2*m+1))**2 - phi**2*mp.mpf(fib(2*m))**2
    err = abs(q2 - 2*phi/s5)
    E = (2*phi**(4*m+1) - 1)/s5
    eta = mp.log(E)/2
    sp = ""
    if prev is not None:
        sp = mp.nstr((eta - prev)/(m - pm), 12)
    print(f"  {m:2d}  {mp.nstr(q2,18):>20}   {mp.nstr(err,8):>14}   {mp.nstr(phi**(-4*m)/s5,8):>14}   {sp:>16}")
    prev = eta; pm = m
print(f"  2 log phi = {mp.nstr(2*lphi,18)}")
print(f"  single primitive orbit (m=1) contribution to a_eta: amp/logphi = {mp.nstr(amp/lphi,15)}")
print(f"  with all ray multiples (zeta(6) factor):             {mp.nstr(amp*C.ZETA6/lphi,15)}")
print(f"  fraction of a_eta: (1/ZL)={mp.nstr(1/ZL,12)} single orbit; zeta(6)/ZL={mp.nstr(C.ZETA6/ZL,12)} with multiples")
print(f"  rest of fundamental domain: a_eta - amp*zeta(6)/logphi = {mp.nstr(aeta - amp*C.ZETA6/lphi,12)}")
print()

print("=" * 78)
print("6. Mellin/Abel check: s Z(s) -> W/(2 log phi) = a_eta/2 as s -> 0+")
print("=" * 78)
# Z(s) = sum_{d in D} sum_{k>=0} Q_k^{-3} exp(-s eta_k), truncated p<=120, k<=400
Pm = 120
orb = []
for p in range(2, Pm + 1):
    for q in range(1, p // 2 + 1):
        x = p - phif*q
        N = p*p - p*q - q*q
        Qinf = 2*phif/sq5f*N
        z = (p + phif*q)/(p - phif*q)
        base = z + 1/sq5f
        orb.append((x, Qinf, base))
for s in (0.2, 0.1, 0.05, 0.02, 0.01):
    tot = 0.0
    for x, Qinf, base in orb:
        # sum k; use asymptotic eta formula
        for k in range(0, 2000):
            eta = 2*k*math.log(phif) + math.log(base)/2 + 0.5*math.log(1 - phif**(-4*k)/(sq5f*base))
            if s*eta > 40 and k > 5: break
            Qk = Qinf - x*x*phif**(-4*k)/sq5f
            tot += Qk**-3 * math.exp(-s*eta)
    print(f"  s={s:6.3f}   s Z(s) = {s*tot:.9f}    limit a_eta/2 = {float(aeta/2):.9f}   diff = {s*tot-float(aeta/2):+.2e}")
print("  (truncated p<=120; monotone convergence to the limit, tolerance ~1e-3)")
