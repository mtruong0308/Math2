#!/usr/bin/env python3
"""
Reproducible checks for REPORT.md (swarm smxut12bf, member m4, direction d3).

All identities are stated in REPORT.md.  Precision: mpmath 80 decimal digits
unless noted.  Run:  python3 verify_sieve_ramanujan.py
"""
import mpmath as mp
from math import gcd, isqrt

mp.mp.dps = 80
PI = mp.pi

# ----------------------------------------------------------------------------
# elementary arithmetic helpers
# ----------------------------------------------------------------------------
def prime_list(N):
    if N < 2:
        return []
    sieve = bytearray(b"\x01") * (N + 1)
    sieve[0:2] = b"\x00\x00"
    for p in range(2, isqrt(N) + 1):
        if sieve[p]:
            sieve[p*p:N+1:p] = b"\x00" * (((N - p*p)//p) + 1)
    return [i for i in range(2, N + 1) if sieve[i]]

def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d*d <= n:
        if n % d == 0:
            return False
        d += 2
    return True

def factor_squarefree(P):
    """distinct prime factors of P (P is squarefree in this script)."""
    fac = []
    n = P
    d = 2
    while d*d <= n:
        if n % d == 0:
            fac.append(d)
            while n % d == 0:
                n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        fac.append(n)
    return fac

def mobius(n):
    if n == 1:
        return 1
    fac = factor_squarefree(n)
    # check square factor
    m = n
    for p in fac:
        m //= p
        if m % p == 0:
            return 0
    return -1 if len(fac) % 2 else 1

def divisors_from_primes(primes):
    ds = [1]
    for p in primes:
        ds += [d*p for d in ds]
    return sorted(ds)

def phi(P):
    return sum(1 for r in range(1, P+1) if gcd(r, P) == 1)

def ramanujan_product(P, m):
    """c_P(m) for squarefree P: prod_{p|P}(p-1 if p|m else -1)."""
    c = 1
    for p in factor_squarefree(P):
        c *= (p - 1) if (m % p == 0) else (-1)
    return c

def ramanujan_divisor_formula(P, m):
    """c_P(m) = sum_{d | (m,P)} d mu(P/d) (valid for all P)."""
    g = gcd(abs(m), P)
    return sum(d * mobius(P // d) for d in range(1, g + 1) if g % d == 0)

def ramanujan_fourier(P, m):
    """c_P(m) = sum_{r mod P, (r,P)=1} exp(2 pi i m r/P), real part."""
    s = mp.fsum([mp.e**(2j * PI * m * r / P)
                 for r in range(1, P + 1) if gcd(r, P) == 1])
    return s

# ----------------------------------------------------------------------------
# theta sums and rigorous bounds
# ----------------------------------------------------------------------------
def direct_sieve_positive(P, t):
    """sum_{n>=1, (n,P)=1} exp(-t n^2), truncated far below 1e-75."""
    N = int(mp.ceil(mp.sqrt((100 * mp.log(10)) / t))) + 25
    val = mp.fsum([mp.e**(-t * n * n)
                   for n in range(1, N + 1) if gcd(n, P) == 1])
    return val, N

def dual_sieve_positive(P, t, M):
    """(sqrt(pi/t)/(2P)) sum_{|m|<=M} c_P(m) exp(-pi^2 m^2/(t P^2))."""
    a = PI**2 / (t * P**2)
    s = mp.mpf(phi(P))  # m = 0
    s += 2 * mp.fsum([mp.mpf(ramanujan_product(P, m)) * mp.e**(-a * m * m)
                      for m in range(1, M + 1)])
    return mp.sqrt(PI / t) / (2 * P) * s

def dual_truncation_bound(P, t, M):
    """Rigorous bound on |positive theta - dual truncation at |m|<=M|."""
    a = PI**2 / (t * P**2)
    N = M + 1
    A = mp.mpf(phi(P)) / P * mp.sqrt(PI / t)
    return A * mp.e**(-a * N * N) / (1 - mp.e**(-2 * a * N))

def min_M_for_bound(P, t, eps):
    lo, hi = -1, 1
    while dual_truncation_bound(P, t, hi) > eps:
        hi *= 2
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if dual_truncation_bound(P, t, mid) <= eps:
            hi = mid
        else:
            lo = mid
    return hi

def full_theta_positive(u):
    """sum_{k>=1} exp(-u k^2)."""
    N = int(mp.ceil(mp.sqrt((100 * mp.log(10)) / u))) + 25
    return mp.fsum([mp.e**(-u * k * k) for k in range(1, N + 1)])

def F_P_direct(P, z, N):
    """F_P(z) = sum_{(n,P)=1} exp(2 pi i n^2 z) = 2 sum_{n>=1,(n,P)=1} ..."""
    return 2 * mp.fsum([mp.e**(2j * PI * n * n * z)
                        for n in range(1, N + 1) if gcd(n, P) == 1])

# ----------------------------------------------------------------------------
# rough composites: composite n whose least prime factor is > y
# ----------------------------------------------------------------------------
def least_prime_factor(n):
    if n % 2 == 0:
        return 2
    d = 3
    while d*d <= n:
        if n % d == 0:
            return d
        d += 2
    return n

def rough_composites(y, N):
    return [n for n in range(2, N + 1)
            if least_prime_factor(n) < n and least_prime_factor(n) > y]

# ============================================================================
print("=" * 78)
print("A. Ramanujan-sum arithmetic (P = 30, 210, 2310)")
print("=" * 78)
for P in (30, 210, 2310):
    R = [r for r in range(1, P + 1) if gcd(r, P) == 1]
    max_diff = mp.mpf(0)
    max_fourier_diff = mp.mpf(0)
    max_abs_over_gcd = mp.mpf(0)
    for m in range(-2*P, 2*P + 1):
        c1 = ramanujan_product(P, m)
        c2 = ramanujan_divisor_formula(P, m)
        max_diff = max(max_diff, abs(c1 - c2))
        if abs(m) <= 12 or m in (P, P + 1):
            c3 = mp.re(ramanujan_fourier(P, m))
            max_fourier_diff = max(max_fourier_diff, abs(c1 - c3))
        max_abs_over_gcd = max(max_abs_over_gcd,
                               mp.mpf(abs(c1)) / gcd(abs(m), P) if m != 0 else mp.mpf(0))
    # Parseval sum_{m=0}^{P-1} c_P(m)^2 = P phi(P)
    parseval = sum(ramanujan_product(P, m)**2 for m in range(P))
    target = P * phi(P)
    # unit/prime equivalence below y^2
    y = max(p for p in prime_list(P) if P % p == 0)  # last prime factor for primorials
    # For P=2310 this is 11; for a primorial this is the sieve bound y.
    bad = []
    for n in range(2, y*y):
        unit = (gcd(n, P) == 1)
        prime_above_y = is_prime(n) and n > y
        if unit != prime_above_y:
            bad.append(n)
    print(f"P={P:4d}  phi(P)={phi(P):3d}  max|c_product-c_divisor|={mp.nstr(max_diff,4)}  max|c_product-c_fourier|={mp.nstr(max_fourier_diff,4)}")
    print(f"         Parseval sum c^2 = {parseval}  (P*phi(P)={target})  "
          f"unit/prime mismatches < {y}^2: {len(bad)}")
    print(f"         max |c_P(m)|/gcd(m,P) = {mp.nstr(max_abs_over_gcd,4)} (for m != 0)")

print()
print("=" * 78)
print("B. Poisson-Ramanujan identity and rigorous dual truncation bound")
print("   eps = 1e-30; M is the least integer with bound <= eps")
print("=" * 78)
eps = mp.mpf('1e-30')
for P in (30, 210):
    for ts in ('0.7', '3.0'):
        t = mp.mpf(ts)
        M = min_M_for_bound(P, t, eps)
        lhs, Ndir = direct_sieve_positive(P, t)
        rhs = dual_sieve_positive(P, t, M)
        err = abs(lhs - rhs)
        bnd = dual_truncation_bound(P, t, M)
        print(f"P={P:3d} t={ts:>4s} phi={phi(P):2d} M={M:4d}  "
              f"direct={mp.nstr(lhs,22)}")
        print(f"      dual  ={mp.nstr(rhs,22)}  |diff|={mp.nstr(err,5)}  "
              f"bound={mp.nstr(bnd,5)}  {'OK' if err <= bnd else 'FAIL'}")

print()
print("=" * 78)
print("C. Dual-width growth from the rigorous bound (eps=1e-30)")
print("   P_y = product of primes <= y: 30 (y=5), 210 (y=7), 2310 (y=11)")
print("=" * 78)
for P in (30, 210, 2310):
    for ts in ('0.7', '3.0'):
        t = mp.mpf(ts)
        M = min_M_for_bound(P, t, eps)
        print(f"P={P:4d} t={ts:>4s}  M={M:5d}  M/(P sqrt(t))={mp.nstr(M/(P*mp.sqrt(t)),8)}")

print()
print("=" * 78)
print("D. Inclusion-exclusion: theta_P(t) = sum_{d|P} mu(d) theta_full(d^2 t)")
print("=" * 78)
for P in (30, 210):
    divs = divisors_from_primes(factor_squarefree(P))
    for ts in ('0.7', '3.0'):
        t = mp.mpf(ts)
        lhs, _ = direct_sieve_positive(P, t)
        rhs = mp.fsum([mobius(d) * full_theta_positive(d*d*t)
                       for d in divs if mobius(d) != 0])
        print(f"P={P:3d} t={ts:>4s}  |inclusion-exclusion diff|={mp.nstr(abs(lhs-rhs),5)}")

print()
print("=" * 78)
print("E. Exact modularity check F_P(gamma z) = nu (cz+d)^(1/2) F_P(z)")
print("   P=30, level 4P^2=3600, gamma in Gamma_0(3600)")
print("=" * 78)
P = 30
# gamma1 = (1,0;3600,1), nu = 1
c = 4*P*P
z1 = mp.mpc(0, mp.mpf(1)/c)
g1 = (z1 + 0)/(c*z1 + 1)
# gamma2 = (5143,10;3600,7), d=7=3 mod4, Kronecker(3600/7)=1, nu=i^{-1}=-i
a2, b2, c2, d2 = 5143, 10, 3600, 7
z2 = mp.mpc(0, mp.mpf(d2)/c2)
g2 = (a2*z2 + b2)/(c2*z2 + d2)
for name, z, g, nu in [("gamma1=(1,0;3600,1)", z1, g1, mp.mpc(1,0)),
                       ("gamma2=(5143,10;3600,7)", z2, g2, mp.mpc(0,-1))]:
    imin = min(mp.im(z), mp.im(g))
    N = int(mp.ceil(mp.sqrt((100*mp.log(10))/(2*PI*imin)))) + 100
    lhs = F_P_direct(P, g, N)
    rhs = nu * mp.sqrt(c*z + d2 if name.startswith("gamma2") else c*z + 1) * F_P_direct(P, z, N)
    print(f"{name}: Im z={mp.nstr(mp.im(z),6)}, Im gamma z={mp.nstr(mp.im(g),6)}, N={N}")
    print(f"   |F(gamma z) - nu(cz+d)^(1/2)F(z)| = {mp.nstr(abs(lhs-rhs),5)}  "
          f"{'OK' if abs(lhs-rhs) < mp.mpf('1e-55') else 'FAIL'}")

print()
print("=" * 78)
print("F. Prime extraction: Theta_pr = sum_{p<=y} + theta_{P_y}^+ - e^{-t} - E_y")
print("   E_y = sum_{composite n, P^-(n)>y} e^{-t n^2}, bound using next prime q>y")
print("=" * 78)
for y, P in ((5, 30), (7, 210)):
    q = next(p for p in range(y+1, 10000) if is_prime(p))
    for ts in ('0.01', '0.1', '0.7'):
        t = mp.mpf(ts)
        thetaP, _ = direct_sieve_positive(P, t)
        E = mp.fsum([mp.e**(-t * n * n) for n in rough_composites(y, 2000)])
        Ebnd = mp.e**(-t * mp.mpf(q)**4) * (1 + 1/(2*t*q*q))
        # primes up to a point where the Gaussian tail is < 1e-100
        pmax = int(mp.ceil(mp.sqrt((120*mp.log(10))/t))) + 100
        ps = prime_list(pmax)
        sum_pr = mp.fsum([mp.e**(-t * p * p) for p in ps])
        small = mp.fsum([mp.e**(-t * p * p) for p in ps if p <= y])
        rhs = small + thetaP - mp.e**(-t) - E
        res = abs(sum_pr - rhs)
        print(f"y={y:2d} P={P:3d} t={ts:>4s} q={q:2d}  E_y={mp.nstr(E,8)}  "
              f"bound={mp.nstr(Ebnd,8)}  residual={mp.nstr(res,5)}  "
              f"{'OK' if res < mp.mpf('1e-70') and E <= Ebnd else 'FAIL'}")
