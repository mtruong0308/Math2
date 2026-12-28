#!/usr/bin/env python3
"""
Independent numerical audit of the r = phi amplitude notes and the prior
Lean formalisation (swarm smxuwhn05, member m5, direction d4).

Nothing here imports results/cone_core.py or any results/*.py: all constants,
sums and orbit laws are recomputed from the definitions in the notes.

Checks:
  A. 50-digit constants and identities quoted in kk-phi-lean.md,
     kk-rphi-cone-sums.md and kk-rphi-normalisation.md.
  B. Direct lattice sum  sum_{d in D} N(d)^{-3}  vs  zeta(3) L(3, chi_5),
     D = {p >= 2q, q >= 1}, N(p,q) = p^2 - p q - q^2, with a rigorous tail.
  C. The fibre identity (12.6)  #{d in D : N(d) = N} = sum_{e|N} chi_5(e)
     exhaustively for 1 <= N <= NMAX.
  D. Orbit law M = [[2,1],[1,1]]: exact identities (12.2)/(12.3)/(4.2)/(4.3),
     including a check of the beta_d / delta_k formula of Result 2 vs Result 9.
  E. Phi_one(T), S(k), the constants c_phi, E_drift, Theta, E_extra of
     Result 7 and the boxed bounds 0.404104 / 0.808209 (grid check).
  F. A few sample checks of Fibonacci identities in phi_rapidity.lean.
"""
import math
import mpmath as mp
import numpy as np

mp.mp.dps = 55
DPS = 55

# ----------------------------------------------------------------------------
# Basic constants, from scratch
# ----------------------------------------------------------------------------
SQ5 = mp.sqrt(5)
PHI = (1 + SQ5) / 2
PSI = (1 - SQ5) / 2
LOGPHI = mp.log(PHI)
ZETA3 = mp.zeta(3)
ZETA6 = mp.zeta(6)
PI = mp.pi


def chi5(n: int) -> int:
    r = n % 5
    if r == 0:
        return 0
    return 1 if r in (1, 4) else -1


# L(3, chi_5) via Hurwitz zeta and independently by the period-5 block sum
LCHI5_H = mp.mpf(5) ** (-3) * (
    mp.zeta(3, mp.mpf(1) / 5)
    - mp.zeta(3, mp.mpf(2) / 5)
    - mp.zeta(3, mp.mpf(3) / 5)
    + mp.zeta(3, mp.mpf(4) / 5)
)


def _chi5_block(k):
    k = mp.mpf(k)
    return (
        1 / (5 * k + 1) ** 3
        - 1 / (5 * k + 2) ** 3
        - 1 / (5 * k + 3) ** 3
        + 1 / (5 * k + 4) ** 3
    )


LCHI5_S = mp.nsum(_chi5_block, [0, mp.inf])
ZL = ZETA3 * LCHI5_H
AMP = (2 * PHI / SQ5) ** (-3)
SUMSTAR = AMP * ZL
AETA = SUMSTAR / LOGPHI
BARE = 4 * AMP / LOGPHI          # 5 sqrt5 / (2 phi^3 log phi)

failures = []


def check(name, cond, detail=""):
    status = "PASS" if cond else "FAIL"
    if not cond:
        failures.append(name)
    print(f"[{status}] {name}" + (f"   {detail}" if detail else ""))


def close(a, b, tol):
    return abs(mp.mpf(a) - mp.mpf(b)) <= tol


def fmt(x, n=45):
    return mp.nstr(x, n)


print("=" * 78)
print("A. CONSTANTS")
print("=" * 78)
print("phi          =", fmt(PHI))
print("log phi      =", fmt(LOGPHI))
print("zeta(3)      =", fmt(ZETA3))
print("L(3,chi5) H  =", fmt(LCHI5_H))
print("L(3,chi5) S  =", fmt(LCHI5_S))
print("zeta(6)      =", fmt(ZETA6), "  pi^6/945 =", fmt(PI**6 / 945))
print("Z = z3 L     =", fmt(ZL))
print("A = 5s5/8phi3=", fmt(AMP))
print("Sigma_*      =", fmt(SUMSTAR))
print("a_eta        =", fmt(AETA))
print("4 a_eta      =", fmt(4 * AETA))
print("4A/log phi   =", fmt(BARE))
print("A/log phi    =", fmt(AMP / LOGPHI))

check("L Hurwitz = L series", close(LCHI5_H, LCHI5_S, mp.mpf(10) ** (-50)),
      f"diff={fmt(LCHI5_H - LCHI5_S, 5)}")
check("zeta(6) = pi^6/945", close(ZETA6, PI**6 / 945, mp.mpf(10) ** (-50)))
check("A = 5 sqrt5/(8 phi^3)", close(AMP, 5 * SQ5 / (8 * PHI**3), mp.mpf(10) ** (-50)))
check("a_eta = 5sqrt5/(8phi^3 logphi) Z",
      close(AETA, 5 * SQ5 / (8 * PHI**3 * LOGPHI) * ZL, mp.mpf(10) ** (-50)))
check("4 a_eta = 5sqrt5/(2phi^3 logphi) Z",
      close(4 * AETA, 5 * SQ5 / (2 * PHI**3 * LOGPHI) * ZL, mp.mpf(10) ** (-50)))
check("4a_eta/(4A/logphi) = Z", close(4 * AETA / BARE, ZL, mp.mpf(10) ** (-50)))
check("4a_eta - 4A/logphi = (Z-1)*4A/logphi",
      close(4 * AETA - BARE, (ZL - 1) * BARE, mp.mpf(10) ** (-50)))

print()
print("Quoted decimal strings (error vs 55-digit value):")
quoted = [
    ("kk-phi-lean.md  a_eta (line 175/265)", "0.7044788044263496475", AETA),
    ("kk-phi-lean.md  Sigma_* (line 180)", "0.3390035311938", SUMSTAR),
    ("kk-phi-lean.md  a_eta (line 247)", "0.7044788044263496", AETA),
    ("kk-rphi-cone-sums.md Z (0.3)", "1.0275480117416704481", ZL),
    ("kk-rphi-cone-sums.md A (0.3)", "0.32991502812526287949", AMP),
    ("kk-rphi-cone-sums.md a_eta (0.4)", "0.70447880442634964756", AETA),
    ("kk-rphi-cone-sums.md Sigma_* (0.6)", "0.3390035311938111574", SUMSTAR),
    ("kk-rphi-cone-sums.md 4A/logphi (0.8)", "2.7423684202639802249", BARE),
    ("kk-rphi-cone-sums.md 4a_eta (0.9)", "2.8179152177053985902", 4 * AETA),
    ("kk-rphi-normalisation.md Z (line 40)", "1.0275480117416704695", ZL),
    ("kk-rphi-normalisation.md a_eta (line 41)", "0.7044788044263496622", AETA),
    ("kk-rphi-normalisation.md Sigma_* (line 42)", "0.3390035311938111645", SUMSTAR),
    ("kk-rphi-normalisation.md 4a_eta (line 96)", "2.8179152177053986", 4 * AETA),
]
for name, s, val in quoted:
    err = mp.mpf(s) - val
    ndec = len(s.split(".")[1])
    flag = "" if abs(err) < mp.mpf(10) ** (-(ndec - 1)) else "   <-- MISMATCH beyond rounding"
    print(f"  {name:48s} {s:24s} err={fmt(err, 4)}{flag}")

print()
print("=" * 78)
print("B. DIRECT SUM OVER D = {p >= 2q, q >= 1}:  sum N(d)^-3 vs zeta(3)L(3,chi5)")
print("=" * 78)


def sum_D_direct(R=4000):
    """Sum over q>=1, s>=0, q+s<=R, N = q^2 + 3 q s + s^2 (p = 2q+s), longdouble."""
    LD = np.longdouble
    tot = LD(0)
    comp = LD(0)
    for q in range(1, R + 1):
        s = np.arange(0, R - q + 1, dtype=np.int64)
        qL = LD(q)
        sL = s.astype(LD)
        N = qL * qL + 3 * qL * sL + sL * sL
        y = np.sum(N ** (-3), dtype=LD) - comp
        t = tot + y
        comp = (t - tot) - y
        tot = t
    # rigorous tail: N >= (q+s)^2, and #{q>=1,s>=0 : q+s=n} = n, so
    # sum_{q+s>R} N^-3 <= sum_{n>R} n * n^-6 = sum_{n>R} n^-5
    # <= int_R^inf x^-5 dx + R^-5 = 1/(4 R^4) + R^-5.
    Rl = LD(R)
    tail = 1 / (4 * Rl**4) + 1 / Rl**5
    return tot, tail


t0 = __import__("time").time()
S_D, tail_D = sum_D_direct(10000)
dt = __import__("time").time() - t0
print(f"  q+s<=10000 sum = {np.format_float_positional(S_D, precision=20)}  ({dt:.1f}s)")
print(f"  rigorous tail <= {float(tail_D):.3e}")
print(f"  zeta(3)L      = {fmt(ZL, 25)}")
print(f"  difference    = {fmt(mp.mpf(str(S_D)) - ZL, 8)}   (|tail| bound {float(tail_D):.3e})")
check("|sum_D N^-3 - zeta(3)L(3,chi5)| < 1e-14 + tail",
      abs(mp.mpf(str(S_D)) - ZL) < mp.mpf("1e-14") + mp.mpf(str(tail_D)))

# also check the orbit weight identity sum_D Qinf^-3 = A Z
S_Qinf = S_D * np.longdouble(str(AMP))
print(f"  A * sum_D N^-3 = {np.format_float_positional(S_Qinf, precision=20)}")
print(f"  Sigma_*        = {fmt(SUMSTAR, 25)}")
check("A * sum_D N^-3 = Sigma_* to 1e-14",
      abs(mp.mpf(str(S_Qinf)) - SUMSTAR) < mp.mpf("1e-14"))

print()
print("=" * 78)
print("C. FIBRE IDENTITY (12.6):  #{d in D : N(d)=N} = sum_{e|N} chi5(e)")
print("=" * 78)
NMAX = 200000
# divisor sums of chi5 by sieve
sieve = [0] * (NMAX + 1)
for e in range(1, NMAX + 1):
    c = chi5(e)
    if c:
        for m in range(e, NMAX + 1, e):
            sieve[m] += c
# enumerate D with N <= NMAX
counts = [0] * (NMAX + 1)
qmax = math.isqrt(NMAX) + 2
npairs = 0
for q in range(1, qmax + 1):
    # N = p^2 - p q - q^2 <= NMAX, p >= 2q
    p = 2 * q
    while True:
        N = p * p - p * q - q * q
        if N > NMAX:
            break
        counts[N] += 1
        npairs += 1
        p += 1
bad = [N for N in range(1, NMAX + 1) if counts[N] != sieve[N]]
print(f"  enumerated pairs in D with N<= {NMAX}: {npairs}")
print(f"  first mismatch: {bad[:5] if bad else 'none'}")
check("fibre identity (12.6) exhaustive up to 200000", len(bad) == 0,
      f"mismatches={len(bad)}")
# A1 sharp bound count <= floor(sqrt N)
badbound = [N for N in range(1, NMAX + 1) if counts[N] > math.isqrt(N)]
print(f"  violations of #{'{'}N{'='}N{'}'} <= floor(sqrt N): {badbound[:5] if badbound else 'none'}")
check("A1 sharp bound fibreCount N <= floor(sqrt N)", len(badbound) == 0)
zero_fibres = [N for N in range(1, 100) if sieve[N] == 0][:15]
print("  N<=100 with empty fibre (sum chi5(e)=0):", zero_fibres)
print("  check e.g. N=2,3,7,13,17,18:", [(N, sieve[N], counts[N]) for N in (2, 3, 7, 13, 17, 18)])

print()
print("=" * 78)
print("D. ORBIT LAW M(p,q) = (2p+q, p+q)")
print("=" * 78)


def M(v):
    p, q = v
    return (2 * p + q, p + q)


samples = [(2, 1), (3, 1), (4, 1), (5, 2), (7, 3), (8, 1), (11, 2)]
allok = True
for d in samples:
    p0, q0 = d
    x = mp.mpf(p0) - PHI * q0
    v0 = mp.mpf(p0) - PSI * q0
    N = p0 * p0 - p0 * q0 - q0 * q0
    Qinf = 2 * PHI / SQ5 * N
    beta_result2 = (1 / (2 * PHI)) * x / v0
    beta_result9_printed = x / (SQ5 * v0)
    beta_result9_corrected = x / (2 * PHI * v0)
    theta = mp.log((2 * PHI / SQ5) * v0 / x) / 2
    ok = True
    v = d
    for k in range(8):
        pk, qk = v
        Xk = pk - PHI * qk
        Qk = mp.mpf(pk) ** 2 - PHI**2 * mp.mpf(qk) ** 2
        etak = mp.log((pk + PHI * qk) / (pk - PHI * qk)) / 2
        if not close(Xk, x * PHI ** (-2 * k), mp.mpf("1e-40")):
            ok = False
        if not close(Qk, Qinf - x * x * PHI ** (-4 * k) / SQ5, mp.mpf("1e-40")):
            ok = False
        if not close(Qk, 2 * PHI / SQ5 * N - PHI ** (-4 * k) * x * x / SQ5, mp.mpf("1e-40")):
            ok = False
        # eta identity with beta = x/(2 phi v0) (Result 2 / corrected Result 9)
        eta_pred = 2 * k * LOGPHI + theta + mp.log(1 - beta_result2 * PHI ** (-4 * k)) / 2
        if not close(etak, eta_pred, mp.mpf("1e-40")):
            ok = False
        v = M(v)
    # compare the printed and corrected delta_0
    delta_printed = mp.log(1 - beta_result9_printed) / 2
    delta_corrected = mp.log(1 - beta_result9_corrected) / 2
    eta0 = mp.log((p0 + PHI * q0) / (p0 - PHI * q0)) / 2
    eta_theta_delta = theta + delta_corrected
    print(f"  d={d}: ok={ok}  theta={fmt(theta,15)}  eta0={fmt(eta0,15)}  "
          f"delta0(corrected)={fmt(delta_corrected,12)}  delta0(printed sqrt5)={fmt(delta_printed,12)}")
    if not close(eta0, eta_theta_delta, mp.mpf("1e-40")):
        print("     eta0 != theta+delta_corrected")
        ok = False
    allok = allok and ok
check("orbit identities X_k, Q_k, Qinf, eta_k on samples", allok)
# Fibonacci ray
d = (2, 1)
x = 2 - PHI
v0 = 2 - PSI
print(f"  Fibonacci d=(2,1): x={fmt(x,20)} (=phi^-2: {fmt(PHI**-2,20)}), "
      f"v0={fmt(v0,20)} (=phi^2: {fmt(PHI**2,20)})")
print(f"  beta_R2 = x/(2 phi v0) = {fmt((x/(2*PHI*v0)),20)}")
print(f"  x/(sqrt5 v0) = {fmt(x/(SQ5*v0),20)}  <- printed in Result 9 (4.3)")
print("  |delta_1| max quoted in Result 7 (3.10) = 0.0230664591")
print(f"  -1/2 log(1 - x/(2phi v0)) = {fmt(-mp.log(1-x/(2*PHI*v0))/2,20)}")
print(f"  -1/2 log(1 - x/(sqrt5 v0)) = {fmt(-mp.log(1-x/(SQ5*v0))/2,20)}")

print()
print("=" * 78)
print("E. PHI_one(T) / S(k) / Result 7 constants")
print("=" * 78)
LD = np.longdouble
PHI_LD = (1 + np.sqrt(LD(5))) / 2
SQ5_LD = np.sqrt(LD(5))


def delta_phi_array(q):
    """delta_q = ceil(q phi) - q phi, exact integer check."""
    q = np.asarray(q, dtype=np.int64)
    qq5 = 5 * q * q
    u = np.floor(q.astype(LD) * np.sqrt(LD(5))).astype(np.int64)
    for _ in range(2):
        u += (qq5 >= (u + 1) * (u + 1)).astype(np.int64)
        u -= (qq5 < u * u).astype(np.int64)
    p = (q + u) // 2 + 1
    NL = (2 * p - q).astype(LD)
    QL = q.astype(LD)
    d = (NL * NL - qq5.astype(LD)) / (2 * (NL + QL * np.sqrt(LD(5))))
    return d, p


def Phi_one(T, J=12):
    """Independent evaluation of Phi_one(T) = sum_{q>=1, p>phi q, eta<T} Q^-3.

    For fixed q, p = ceil(q phi) + j, j>=0.  The condition eta<T is
    p > phi q coth(T), i.e. (ceil(q phi) - q phi) + j > q phi (coth T - 1).
    """
    Tm = mp.mpf(T)
    coth = mp.cosh(Tm) / mp.sinh(Tm)
    thr = float(PHI * (coth - 1))
    Qmax = int((1 + J) / thr) + 2
    q = np.arange(1, Qmax + 1, dtype=np.int64)
    d, p = delta_phi_array(q)
    tot = LD(0)
    for j in range(J + 1):
        dj = d + j
        mask = dj > LD(q) * LD(thr)
        Q = dj * (2 * PHI_LD * LD(q) + dj)
        tot += np.sum(np.where(mask, LD(1) / Q**3, LD(0)), dtype=LD)
    # remainder: for j>J, p >= j, Q >= 2 phi q j, term <= 1/(8 phi^3 q^3 j^3)
    # sum_{q>=1} q^-3 = zeta(3), sum_{j>J} j^-3 <= 1/(2 J^2)
    rem = float(ZETA3**2 / (8 * PHI**3)) * (1.0 / (2 * J * J))
    return float(tot), rem


# independent recomputation of the Result 7 constants with p <= 2000
P = 2000
Wsum = LD(0)
Sth = LD(0)
Edrift_act = LD(0)
Edrift_bnd = LD(0)
invphi4 = float(PHI**-4)
phif = float(PHI)
sq5f = float(SQ5)
for p in range(2, P + 1):
    q = np.arange(1, p // 2 + 1, dtype=np.int64)
    qL = q.astype(LD)
    pL = LD(p)
    x = pL - PHI_LD * qL
    N = pL * pL - pL * qL - qL * qL
    Qinf = (2 * PHI_LD / SQ5_LD) * N
    z = (pL + PHI_LD * qL) / x
    th = np.log(z + 1 / SQ5_LD) / 2
    w = Qinf ** (-3)
    Wsum += np.sum(w, dtype=LD)
    Sth += np.sum(w * th, dtype=LD)
    Qk = Qinf.copy()
    for k in range(0, 30):
        Qk = Qinf - x * x * (LD(invphi4) ** k) / SQ5_LD
        Edrift_act += np.sum(Qk ** (-3) - w, dtype=LD)
    Q0 = Qinf - x * x / SQ5_LD
    Edrift_bnd += np.sum(3 * x * x / (SQ5_LD * Q0**4 * (1 - LD(invphi4))), dtype=LD)
tailW = float(PHI**6) / P**4
theta_max = float(mp.log(4 * PHI + 3 + 1 / SQ5) / 2)
tailSth = theta_max * tailW
tailDrift = float(8 * PHI**12 / P**4) * float(3 / (SQ5 * (1 - PHI**-4)))
Wrig = float(Wsum + LD(tailW))
cphi = float(Sth + LD(tailSth)) / (2 * float(LOGPHI))
Edrift_rig = float(Edrift_bnd + LD(tailDrift))
u_delta = float(PHI**-4 / (SQ5 * (1 + 1 / SQ5)))
delta1_max = -0.5 * math.log(1 - u_delta)
Textra = delta1_max / (2 * float(LOGPHI)) * Wrig
upper = -cphi + Wrig + Edrift_rig + Textra
Phi_theta, rem_theta = Phi_one(theta_max, J=12)
main_theta = theta_max * Wrig / (2 * float(LOGPHI))
bound_all = max(cphi, main_theta, Phi_theta + rem_theta, abs(upper))
print(f"  sum w_d (p<=2000) = {float(Wsum):.15f}  tail<={tailW:.2e}")
print(f"  W = Sigma_*       = {fmt(SUMSTAR,18)}  diff={SUMSTAR - mp.mpf(str(Wsum))}")
print(f"  sum w theta       = {float(Sth):.15f}  tail<={tailSth:.2e}")
print(f"  c_phi             = {cphi:.12f}   (note 0.40242104307...)")
print(f"  E_drift actual    = {float(Edrift_act):.12f}  (note 0.059458299797...)")
print(f"  E_drift bound     = {float(Edrift_bnd):.12f} + tail {tailDrift:.2e} = {Edrift_rig:.12f}")
print(f"  Theta             = {theta_max:.15f}  (note 1.147243674820456...)")
print(f"  |delta_1| max     = {delta1_max:.10f}   E_extra <= {Textra:.10f}")
print(f"  upper endpoint    = {upper:.10f}   (note 0.0110316838...)")
print(f"  Phi(theta_max)    = {Phi_theta:.10f} +- {rem_theta:.2e}; main(theta_max) = {main_theta:.12f}")
print(f"  bound_all         = {bound_all:.10f}  (note 0.4041044263...)")
check("bound_all < 0.42 and < 0.404105", bound_all < 0.42 and bound_all < 0.404105)
check("2*bound_all < 0.808209 < 1.6", 2 * bound_all < 0.808209 < 1.6)

print()
print("  T       Phi_one(T)        main               E=Phi-main       |E|<0.404105")
mx = 0
for T in [0.5, 1.0, 1.1242, 1.5, 2.0, 2.5, 3.0, 4.0, 5.0, 6.0]:
    val, rem = Phi_one(T, J=12)
    main = T * float(SUMSTAR) / (2 * float(LOGPHI))
    E = val - main
    mx = max(mx, abs(E))
    print(f"  {T:5.3f}   {val:15.10f}   {main:15.10f}   {E:+13.8f}    {abs(E)<0.404105}")
check("grid |E_phi(T)| < 0.404105", mx < 0.404105, f"max={mx:.8f}")

print()
print("  k       T=atanh(phi/k)    S(k)              zeta6+a_eta T     diff         |diff|<0.808209")
for kk in [2.0, 2.5, 3.0, 4.0, 5.0, 10.0, 100.0]:
    Tm = mp.atanh(PHI / mp.mpf(kk))
    v, rem = Phi_one(float(Tm), J=12)
    Sk = float(ZETA6) + 2 * v
    main = float(ZETA6) + float(AETA) * float(Tm)
    diff = Sk - main
    print(f"  {kk:6.2f}  {float(Tm):13.8f}   {Sk:15.9f}   {main:15.9f}  {diff:+.8f}   {abs(diff)<0.808209}")
    check(f"|S({kk})-zeta6-a_eta T| < 0.808209", abs(diff) < 0.808209)

print()
print("  Check S(k) = zeta(6) + 2 Phi_one(atanh(phi/k)) at k=3,4 (same computation):")
for kk in [3.0, 4.0]:
    Tm = mp.atanh(PHI / mp.mpf(kk))
    v, rem = Phi_one(float(Tm), J=12)
    print(f"    k={kk}: Phi_one={v:.10f}  zeta6+2Phi={float(ZETA6)+2*v:.10f}")

print()
print("=" * 78)
print("F. FIBONACCI IDENTITIES (phi_rapidity.lean)")
print("=" * 78)


def fib(n):
    a, b = 0, 1
    for _ in range(n):
        a, b = b, a + b
    return a


ok = True
for m in [1, 4, 8, 12, 16, 20]:
    q2 = mp.mpf(fib(2 * m + 1)) ** 2 - PHI**2 * mp.mpf(fib(2 * m)) ** 2
    err = abs(q2 - 2 * PHI / SQ5)
    exact = PHI ** (-4 * m) / SQ5
    E = (2 * PHI ** (4 * m + 1) - 1) / SQ5
    # F_{2m+1}^2 has ~8 digits for m=20; 55-dps evaluation has ~38 dps absolute
    if not close(err, exact, mp.mpf("1e-30")) or not close(q2, 2 * PHI / SQ5 - exact, mp.mpf("1e-30")):
        ok = False
    print(f"  m={m:2d}: q2m={fmt(q2,20)}  |q2m-2phi/sqrt5|={fmt(err,10)}  phi^-4m/sqrt5={fmt(exact,10)}")
check("qFib_closed / qFib_exact numerical values", ok)

print()
print("=" * 78)
print("FAILURES:", failures if failures else "none")
print("=" * 78)
