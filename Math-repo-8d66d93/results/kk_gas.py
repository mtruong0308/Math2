#!/usr/bin/env python3
"""
kk_gas.py -- KK momentum tower: full lattice vs prime-restricted second
quantisation.  Numerical certificates for REPORT.md, Section 6.

Requires numpy and mpmath.  Run: python3 kk_gas.py
"""
import numpy as np
import mpmath as mp

mp.mp.dps = 30

# primes up to 10^7
NMAX = 10_000_000
sieve = bytearray(b'\x01') * (NMAX + 1)
sieve[0:2] = b'\x00\x00'
for i in range(2, int(NMAX ** 0.5) + 1):
    if sieve[i]:
        sieve[i * i:NMAX + 1:i] = b'\x00' * (((NMAX - i * i) // i) + 1)
primes = np.nonzero(sieve)[0].astype(np.float64)
print("primes sieved up to", NMAX, ":", len(primes))

print("\n" + "=" * 78)
print("A. Full KK tower: Xi_KK(t) = prod_{n>=1} (1-e^{-t n})^{-2}")
print("   exact modular identity: Xi_KK(t) = e^{-t/12} (t/(2pi)) eta(2pi i/t)^{-2}")
print("=" * 78)
print(" t        direct -2 sum log(1-e^{-tn})     modular formula          |diff|")
maxdiff = 0.0
for t in [0.5, 0.2, 0.1, 0.05, 0.02, 0.01]:
    M = int(80 / t) + 10
    ns = np.arange(1, M + 1, dtype=np.float64)
    direct = -2.0 * np.sum(np.log(-np.expm1(-t * ns)))
    K = max(1, int(80 * t / (4 * np.pi ** 2)) + 10)
    ks = np.arange(1, K + 1, dtype=np.float64)
    tail = -2.0 * np.sum(np.log(-np.expm1(-4 * np.pi ** 2 * ks / t)))
    mod = np.pi ** 2 / (3 * t) - t / 12 + np.log(t / (2 * np.pi)) + tail
    diff = abs(direct - mod)
    maxdiff = max(maxdiff, diff)
    print(f"{t:5.3f}   {direct:26.15f}   {mod:26.15f}   {diff:.2e}")
print("max |diff| over table =", f"{maxdiff:.2e}")

print("\n" + "=" * 78)
print("B. Prime-restricted KK tower, linear momenta: F_1(t) = sum_p -log(1-e^{-t p})")
print("   asymptotic (PNT): F_alpha(t) ~ Gamma(1/alpha) zeta(1+1/alpha) / (t^{1/alpha} log(1/t))")
print("=" * 78)
print(" t           F_1(t)            asym Alpha=1       ratio F_1/asym")
for t in [1e-2, 3e-3, 1e-3, 3e-4, 1e-4, 3e-5, 1e-5, 3e-6]:
    ps = primes[primes < min(NMAX, 55.0 / t)]
    F = -float(np.sum(np.log(-np.expm1(-t * ps))))
    asym = float(mp.pi ** 2 / (6 * t * mp.log(1 / t)))
    print(f"{t:8.1e}   {F:14.7f}   {asym:16.7f}   {F/asym:10.6f}")

print("\n" + "=" * 78)
print("C. Prime-restricted KK tower, squared momenta: F_2(t) = sum_p -log(1-e^{-t p^2})")
print("   asymptotic: Gamma(1/2) zeta(3/2) / (sqrt(t) log(1/t))")
print("=" * 78)
print(" t           F_2(t)            asym Alpha=2       ratio F_2/asym")
for t in [1e-4, 3e-5, 1e-5, 3e-6, 1e-6, 1e-7]:
    ps = primes[primes < min(NMAX, np.sqrt(60.0 / t))]
    F = -float(np.sum(np.log(-np.expm1(-t * ps ** 2))))
    asym = float(mp.sqrt(mp.pi) * mp.zeta(mp.mpf('1.5')) / (mp.sqrt(t) * mp.log(1 / t)))
    print(f"{t:8.1e}   {F:14.7f}   {asym:16.7f}   {F/asym:10.6f}")

print("\n" + "=" * 78)
print("D. Prime restriction vs full lattice: ratio 2 F_1(t) / log Xi_KK(t)")
print("   predicted by PNT: ~ 1/log(1/t)")
print("=" * 78)
print(" t         2 F_1(t)           log Xi_KK(t)       ratio       1/log(1/t)")
for t in [1e-2, 1e-3, 1e-4, 1e-5, 3e-6]:
    ps = primes[primes < min(NMAX, 55.0 / t)]
    Fp = -2.0 * float(np.sum(np.log(-np.expm1(-t * ps))))
    # full modular formula (exponentially accurate for small t)
    K = max(1, int(80 * t / (4 * np.pi ** 2)) + 10)
    ks = np.arange(1, K + 1, dtype=np.float64)
    tail = -2.0 * np.sum(np.log(-np.expm1(-4 * np.pi ** 2 * ks / t)))
    full = np.pi ** 2 / (3 * t) - t / 12 + np.log(t / (2 * np.pi)) + tail
    print(f"{t:8.1e}   {Fp:14.5f}   {full:16.5f}   {Fp/full:10.6f}   {1/np.log(1/t):10.6f}")

print("\nkk_gas.py completed.")
