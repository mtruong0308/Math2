#!/usr/bin/env python3
"""
primon.py -- numerical certificates for REPORT.md (Euler product and
second quantisation of prime-restricted towers).

Requirements: Python 3 with mpmath (tested with mpmath 1.3.0, mp.dps=80)
and numpy (only for the fractional-part sum and sieve tables).
Run:  python3 primon.py
All printed decimals are produced by this script; no numbers are hard-coded
except the known constants needed only as comparison values (which are also
recomputed where noted).
"""
import mpmath as mp
import numpy as np
from functools import lru_cache

mp.mp.dps = 80

# ----------------------------------------------------------------------
# Mobius values and prime zeta P(s) = sum_p p^{-s} by Mobius inversion
# P(s) = sum_{k>=1} mu(k)/k * log zeta(k s),  Re s > 1.
# ----------------------------------------------------------------------
MU_LIMIT = 500
mu = [0] * (MU_LIMIT + 1)
mu[1] = 1
_primes = []
_comp = [False] * (MU_LIMIT + 1)
for i in range(2, MU_LIMIT + 1):
    if not _comp[i]:
        _primes.append(i)
        mu[i] = -1
    for p in _primes:
        if i * p > MU_LIMIT:
            break
        _comp[i * p] = True
        if i % p == 0:
            mu[i * p] = 0
            break
        mu[i * p] = -mu[i]

@lru_cache(maxsize=None)
def P(s):
    """Prime zeta P(s) for real s>1, by Mobius inversion (80 dps)."""
    tot = mp.mpf(0)
    for k in range(1, 400):
        if k * s > 250 and k > 1:
            break
        m = mu[k]
        if m == 0:
            continue
        tot += mp.mpf(m) / k * mp.log(mp.zeta(k * s))
    return tot

def primes_upto(n):
    sieve = bytearray(b'\x01') * (n + 1)
    sieve[0:2] = b'\x00\x00'
    for i in range(2, int(n ** 0.5) + 1):
        if sieve[i]:
            sieve[i * i:n + 1:i] = b'\x00' * (((n - i * i) // i) + 1)
    return [int(i) for i in range(n + 1) if sieve[i]]

PRIMES_2000 = primes_upto(2000)

def P_gt_p(p, s):
    """sum_{q>p, q prime} q^{-s}, accurate for s>=1.5 and p<=11 at 80 dps."""
    if s <= 20:
        small = mp.mpf(0)
        for q in PRIMES_2000:
            if q <= p:
                small += mp.power(q, -s)
            else:
                break
        return P(s) - small
    return mp.fsum(mp.power(q, -s) for q in PRIMES_2000 if q > p)

def C_p(p, beta, Kmax=400):
    """C_p(beta) = prod_{q != p} (1 - (p/q)^beta)^{-1}, beta>1."""
    pref = mp.mpf(1)
    for q in PRIMES_2000:
        if q >= p:
            break
        pref *= 1 / (1 - mp.power(mp.mpf(p) / q, beta))
    tot = mp.mpf(0)
    for k in range(1, Kmax + 1):
        s = k * beta
        t = mp.power(p, s) * P_gt_p(p, s) / k
        tot += t
        if abs(t) < mp.mpf('1e-70'):
            break
    return pref * mp.exp(tot)

def header(title):
    print("\n" + "=" * 78)
    print(title)
    print("=" * 78)

# ----------------------------------------------------------------------
header("1. Prime zeta values and the Hagedorn constants")
# ----------------------------------------------------------------------
P2 = P(2)
P3 = P(3)
P4 = P(4)
P15 = P(mp.mpf('1.5'))
print("P(1.5) =", mp.nstr(P15, 50))
print("P(2)   =", mp.nstr(P2, 50))
print("P(3)   =", mp.nstr(P3, 50))
print("P(4)   =", mp.nstr(P4, 50))

K_S = 150
S = mp.fsum(P(k) / k for k in range(2, K_S + 1))
CN = mp.fsum(P(k) for k in range(2, K_S + 1))
tail_bound_S = mp.mpf(3) * mp.power(2, -K_S) / K_S
print("\nS  := sum_{k>=2} P(k)/k =", mp.nstr(S, 50))
print("     rigorous tail bound < 3*2^{-K}/K at K=%d: %s" % (K_S, mp.nstr(tail_bound_S, 5)))
print("C_N:= sum_{k>=2} P(k)   =", mp.nstr(CN, 50), "  ( = sum_p 1/(p(p-1)) )")
print("C_N - S                 =", mp.nstr(CN - S, 50))
print("exp(S)                  =", mp.nstr(mp.exp(S), 50))
print("exp(-S)                 =", mp.nstr(mp.exp(-S), 50))

# Hagedorn near beta=1
print("\nHagedorn approach beta -> 1+ : eps = beta-1")
print(" eps          P(1+eps)+log(eps)      zeta/exp(P)         eps*exp(P)       ")
for eps in [mp.mpf('1e-2'), mp.mpf('1e-4'), mp.mpf('1e-6'), mp.mpf('1e-8')]:
    b = 1 + eps
    Pv = P(b)
    z = mp.zeta(b)
    print(f"{mp.nstr(eps,2):>8s}   {mp.nstr(Pv+mp.log(eps),18):>20s}   "
          f"{mp.nstr(z/mp.exp(Pv),16):>18s}   {mp.nstr(eps*mp.exp(Pv),16):>18s}")
print("limits:        -S =", mp.nstr(-S, 18), "   e^S =", mp.nstr(mp.exp(S), 16),
      "   e^-S =", mp.nstr(mp.exp(-S), 16))

# Thermodynamics near beta=1
print("\nThermodynamic functions: n(beta), u(beta)=-zeta'/zeta, s=log zeta + beta u")
print(" eps         n-log(1/eps)        u-1/eps          s - [1/eps+log(1/eps)+1-gamma]")
for eps in [mp.mpf('1e-2'), mp.mpf('1e-4'), mp.mpf('1e-6'), mp.mpf('1e-8')]:
    b = 1 + eps
    Pv = P(b)
    nval = Pv + mp.fsum(P(k * b) for k in range(2, 200))
    z = mp.zeta(b)
    u = -mp.diff(mp.zeta, b) / z
    sv = mp.log(z) + b * u
    target_s = 1 / eps + mp.log(1 / eps) + 1 - mp.euler
    print(f"{mp.nstr(eps,2):>8s}   {mp.nstr(nval-mp.log(1/eps),16):>18s}   "
          f"{mp.nstr(u-1/eps,16):>16s}   {mp.nstr(sv-target_s,16):>28s}")
print("limits:   C_N-S =", mp.nstr(CN - S, 16), "   -gamma =", mp.nstr(-mp.euler, 16), "   0")

# ----------------------------------------------------------------------
header("2. Canonical sectors Z_N(beta) = sum_{Omega(n)=N} n^{-beta}")
# ----------------------------------------------------------------------
def canonical_table(beta, Nmax=30):
    print("\nbeta =", mp.nstr(beta, 6))
    c = {p: C_p(p, beta) for p in [2, 3, 5, 7]}
    for p in [2, 3, 5, 7]:
        print(f"  C_{p}(beta) = {mp.nstr(c[p], 30)}")
    Z = [mp.mpf(1)]
    for N in range(1, Nmax + 1):
        Z.append(mp.fsum(P(k * beta) * Z[N - k] for k in range(1, N + 1)) / N)
    print("    N         Z_N              rel1(2)          rel2(3)          rel3(5)          rel4(7)")
    for N in [1, 2, 3, 4, 5, 8, 10, 15, 20, 30]:
        terms = [mp.power(p, -N * beta) * c[p] for p in [2, 3, 5, 7]]
        approx = mp.mpf(0)
        rels = []
        for j in range(4):
            approx += terms[j]
            rels.append(Z[N] / approx - 1)
        print(f"{N:5d}  {mp.nstr(Z[N],15):>18s}  " +
              "  ".join(f"{mp.nstr(r,7):>14s}" for r in rels))

for beta in [mp.mpf('1.5'), mp.mpf(2), mp.mpf(3)]:
    canonical_table(beta)

# ----------------------------------------------------------------------
header("3. q-bounded primon gas: residue 1/zeta(q+1) at beta=1")
# ----------------------------------------------------------------------
print(" q      target 1/zeta(q+1)       eps=1e-4 error        eps=1e-6 error")
for q in [1, 2, 3, 5, 10]:
    target = 1 / mp.zeta(q + 1)
    errs = []
    for eps in [mp.mpf('1e-4'), mp.mpf('1e-6')]:
        b = 1 + eps
        val = (b - 1) * mp.zeta(b) / mp.zeta((q + 1) * b)
        errs.append(val - target)
    print(f"{q:3d}   {mp.nstr(target,18):>20s}   {mp.nstr(errs[0],10):>16s}   {mp.nstr(errs[1],10):>16s}")
print("infinity (bosonic): target 1, errors 0 identically: zeta(b) ~ 1/(b-1)")

print("\nCounts of (q+1)-free integers <= X  (exact by inclusion-exclusion):")
def mobius_list(n):
    mu = [0] * (n + 1); mu[1] = 1; primes = []; comp = [False] * (n + 1)
    for i in range(2, n + 1):
        if not comp[i]:
            primes.append(i); mu[i] = -1
        for p in primes:
            if i * p > n: break
            comp[i * p] = True
            if i % p == 0:
                mu[i * p] = 0; break
            mu[i * p] = -mu[i]
    return mu

for X in [10**6, 10**7]:
    for q in [1, 2, 3]:
        D = int(round(X ** (1.0 / (q + 1))))
        while (D + 1) ** (q + 1) <= X: D += 1
        while D ** (q + 1) > X: D -= 1
        mu_list = mobius_list(D)
        cnt = sum(mu_list[d] * (X // (d ** (q + 1))) for d in range(1, D + 1))
        target = float(mp.mpf(X) / mp.zeta(q + 1))
        print(f"  X={X:8d} q={q}: count={cnt:9d}  X/zeta(q+1)={target:14.4f}  diff={cnt-target:9.4f}")

# ----------------------------------------------------------------------
header("4. Fractional-part identity and canonical/microcanonical check")
# ----------------------------------------------------------------------
print("Identity: zeta(beta) = beta/(beta-1) - beta * int_1^inf {x} x^{-beta-1} dx")
print("Truncated at N: |zeta - RHS_N| = beta*int_N^inf {x}x^{-beta-1}dx <= N^{-beta}.")
print("(The observed ratio to N^{-beta} is close to 1/2, the mean of {x}.)")
for beta, N in [(mp.mpf(2), 10**5), (mp.mpf(3), 10**4), (mp.mpf('1.5'), 10**6)]:
    n = np.arange(1, N + 1, dtype=np.longdouble)
    b = np.longdouble(beta)
    # exact interval integral sum: [n^{1-b} - (n+b)(n+1)^{-b}] / (b(b-1))
    terms = (n ** (1 - b) - (n + b) * (n + 1) ** (-b)) / (b * (b - 1))
    IN = float(np.sum(terms, dtype=np.longdouble))
    z = float(mp.zeta(beta))
    lhs = float(beta) / (float(beta) - 1) - float(beta) * IN
    bound = float(mp.power(N, -beta))
    print(f"beta={mp.nstr(beta,4):>4s} N={N:8d}  I_N={IN:.15f}  |zeta - RHS_N|={abs(z-lhs):.3e}  bound N^-beta={bound:.3e}  ratio={abs(z-lhs)/bound:.4f}")

# ----------------------------------------------------------------------
header("5. Functional equation and a zero of the completed partition function")
# ----------------------------------------------------------------------
def xi(b):
    return mp.mpf('0.5') * b * (b - 1) * mp.power(mp.pi, -b / 2) * mp.gamma(b / 2) * mp.zeta(b)

print("xi(beta) = 1/2 beta(beta-1) pi^{-beta/2} Gamma(beta/2) zeta(beta)")
for b in [mp.mpf('0.3'), mp.mpf('0.7'), mp.mpf('0.25') + 2j, mp.mpf('0.75') - 2j]:
    diff = xi(b) - xi(1 - b)
    print(f"beta={mp.nstr(b,6):>12s}  |xi(beta)-xi(1-beta)|/|xi(beta)| = {mp.nstr(abs(diff)/abs(xi(b)), 5)}")
rho = mp.zetazero(1)
print("first zero rho_1 =", rho, " |zeta(rho_1)| =", mp.nstr(abs(mp.zeta(rho)), 5))

# ----------------------------------------------------------------------
header("6. Witt identity: log zeta(beta) = sum_{k>=1} P(k beta)/k")
# ----------------------------------------------------------------------
for beta in [mp.mpf('1.5'), mp.mpf(2), mp.mpf(3)]:
    K = 40
    partial = mp.fsum(P(k * beta) / k for k in range(1, K + 1))
    exact = mp.log(mp.zeta(beta))
    # crude rigorous bound on tail: |P(k beta)| <= 2^{1-k beta} for k beta >= 2
    tail_bound = mp.fsum(2 * mp.power(2, -k * beta) / k for k in range(K + 1, K + 400))
    print(f"beta={mp.nstr(beta,4):>4s} K={K}: diff={mp.nstr(partial-exact,8)}  crude tail bound={mp.nstr(tail_bound,5)}")

# ----------------------------------------------------------------------
header("7. Finite prime truncation: log zeta(beta) - log Xi_y(beta), beta=2")
# ----------------------------------------------------------------------
NMAX = 10_000_000
sieve = bytearray(b'\x01') * (NMAX + 1)
sieve[0:2] = b'\x00\x00'
for i in range(2, int(NMAX ** 0.5) + 1):
    if sieve[i]:
        sieve[i * i:NMAX + 1:i] = b'\x00' * (((NMAX - i * i) // i) + 1)
prime_arr = np.nonzero(sieve)[0].astype(np.float64)
print("primes sieved up to", NMAX, ":", len(prime_arr))
print(" y          tail sum_{p>y} p^{-2}    E_1(log y)        ratio")
P2_mp = P(2)
for y in [100, 1000, 10000, 100000, 1000000, 10000000]:
    ps = prime_arr[prime_arr <= y]
    partial = mp.mpf(float(np.sum(1.0 / ps ** 2)))
    tail = P2_mp - partial
    e1 = mp.e1(mp.log(y))
    print(f"{y:9d}   {mp.nstr(tail,12):>20s}   {mp.nstr(e1,12):>16s}   {mp.nstr(tail/e1,8):>10s}")

print("\nAll sections of primon.py completed.")
