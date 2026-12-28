#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
kk_prime_heat.py -- reproducible numerical certificate for REPORT.md

Object: the prime-restricted KK circle heat trace (unit radius, modes k in Z)

    S(t)  = sum_{p prime} exp(-t p^2),      Theta_p(t) = 2 S(t)   (modes +-p)

and its smooth comparison partner

    I(t)  = int_2^inf exp(-t y^2) dy / log y   .

Everything printed below is recomputed by this script (python3 + mpmath + numpy).
Precision: mp.dps = 50 for series manipulations, 30 for quadrature / contour.
All tolerances are printed explicitly.

Sections
  C1  prime-zeta constants  C, B1, c2, c3
  C2  Taylor coefficients of Gamma at 1/2 :  c_j = (-1)^j Gamma^(j)(1/2)/sqrt(pi)
  C3  I(t) against the 1/log(1/t) series  (leading family, all orders)
  C4  S(t) against the family expansion   (k = 1, 2, 3, 5, 6, ...)
  C5  Mellin contour evaluation of S(t): independent cross-check of C4
  C6  full circle contrast (Poisson, zeta(0) = -1/2, zeta(-1) = -1/12)
"""
import math
import time
import mpmath as mp
import numpy as np

mp.mp.dps = 50

# --------------------------------------------------------------------------- #
#  helpers
# --------------------------------------------------------------------------- #
def mobius_upto(n):
    mu = [0] * (n + 1)
    mu[1] = 1
    primes, comp = [], [False] * (n + 1)
    for i in range(2, n + 1):
        if not comp[i]:
            primes.append(i)
            mu[i] = -1
        for p in primes:
            if i * p > n:
                break
            comp[i * p] = True
            if i % p == 0:
                mu[i * p] = 0
                break
            mu[i * p] = -mu[i]
    return mu

MU = mobius_upto(2000)


def primes_np(n):
    sieve = np.ones(n + 1, dtype=bool)
    sieve[:2] = False
    for i in range(2, int(n ** 0.5) + 1):
        if sieve[i]:
            sieve[i * i::i] = False
    return np.nonzero(sieve)[0]


def Pz(u, K=60):
    """P(u) = sum_k mu(k)/k log zeta(k u)   (Re u > 1/2; principal log)."""
    s = mp.mpc(0)
    for k in range(1, K + 1):
        if MU[k] == 0:
            continue
        s += mp.mpf(MU[k]) / k * mp.log(mp.zeta(k * u))
    return s


def S_direct(t, cutoff=75.0):
    """sum_p exp(-t p^2) by sieve; cutoff = t*Pmax^2 (truncation < e^-cutoff)."""
    t = mp.mpf(t)
    Pmax = int(mp.sqrt(cutoff / t)) + 2
    ps = primes_np(Pmax)
    return mp.fsum([mp.e ** (-t * mp.mpf(int(p)) ** 2) for p in ps])


def S_mellin(t, c=mp.mpf(1), T=40, h=mp.mpf('0.03'), K=26):
    """S(t) = (1/2pi i) int_(c) Gamma(s) P(2s) t^{-s} ds     (trapezoid rule)."""
    t = mp.mpf(t)
    L = mp.log(1 / t)
    N = int(T / h)
    tot = mp.mpc(0)
    for j in range(-N, N + 1):
        s = mp.mpc(c, j * h)
        tot += mp.gamma(s) * Pz(2 * s, K) * mp.e ** (s * L)
    return tot * h / (2 * mp.pi)


def I_of_t(t):
    """I(t) = int_2^inf exp(-t y^2) dy/log y = t^{-1/2} int_{log4 - L}^inf e^{-e^w} e^{w/2}/(w+L) dw."""
    t = mp.mpf(t)
    L = mp.log(1 / t)
    f = lambda w: mp.e ** (-mp.e ** w) * mp.e ** (w / 2) / (w + L)
    a = mp.log(4) - L
    W = mp.mpf(5)                       # e^{-e^5} < 1e-60
    pts = sorted(set([a, a + 2, mp.mpf(-10), mp.mpf(-1), mp.mpf(0),
                      mp.mpf(1), mp.mpf(2), W] + [a, W]))
    pts = [x for x in pts if a <= x <= W]
    return mp.e ** (L / 2) * mp.quad(f, pts)


def gamma_taylor(a, N):
    """c_j = Gamma^(j)(a)/j!  (j = 0..N) from the Taylor series of log Gamma."""
    # log Gamma(a+x) = log Gamma(a) + sum_{n>=1} A_n x^n,
    #   A_1 = digamma(a),  A_n = (-1)^n zeta(n,a)/n  (n>=2)
    A = [mp.mpf(0)] * (N + 1)
    if N >= 1:
        A[1] = mp.digamma(a)
    for n in range(2, N + 1):
        A[n] = (-1) ** n * mp.zeta(n, a) / n
    B = [mp.mpf(0)] * (N + 1)
    B[0] = mp.mpf(1)
    for n in range(1, N + 1):
        B[n] = mp.fsum([m * A[m] * B[n - m] for m in range(1, n + 1)]) / n
    g0 = mp.gamma(a)
    return [g0 * b for b in B]


def family(a, L, coeff, N, opt=True):
    """coeff * t^{-a} sum_{j<N} (-1)^j Gamma^(j)(a)/L^{j+1},  t = e^{-L}.

    Returns (value, j_star, min_term_abs).  If opt, truncate at the smallest term.
    """
    c = gamma_taylor(a, N)
    terms = [coeff * mp.e ** (a * L) * (-1) ** j * math.factorial(j)
             * c[j] / L ** (j + 1) for j in range(N + 1)]
    jstar = min(range(len(terms)), key=lambda j: abs(terms[j]))
    if opt:
        return mp.fsum(terms[:jstar + 1]), jstar, abs(terms[jstar])
    return mp.fsum(terms[:N]), N - 1, abs(terms[N - 1])


# --------------------------------------------------------------------------- #
#  C1 : prime-zeta constants
# --------------------------------------------------------------------------- #
def C1():
    print("=" * 78)
    print("C1.  constants of P(s) at its logarithmic singularities")
    print("=" * 78)
    C = mp.fsum([mp.mpf(MU[k]) / k * mp.log(mp.zeta(k)) for k in range(2, 2000)
                 if MU[k] != 0])
    print("  C  := lim_{u->1} (P(u) + log(u-1)) = sum_{k>=2} mu(k)/k log zeta(k)")
    print("      = %s" % mp.nstr(C, 25))
    for d in ['1e-6', '1e-9']:
        d = mp.mpf(d)
        v = mp.re(Pz(1 + d))
        print("      check  P(1+%s) + log(%s) = %s" % (mp.nstr(d, 2), mp.nstr(d, 2),
                                                       mp.nstr(v + mp.log(d), 18)))
    print("  Mertens constant  B_1 = gamma + C = %s" % mp.nstr(mp.euler + C, 25))
    print("      (sum_{p<=x} 1/p - log log x -> B_1)")
    # constants at u = 1/k  :  P(u) = -mu(k)/k log(u-1/k) + c_k + o(1)
    # (truncation K = 500 needed: the Möbius tail is ~ 2^{-K/k}/K)
    for k in (2, 3):
        for d in ['1e-6', '1e-10', '1e-14', '1e-18']:
            d = mp.mpf(d)
            u = mp.mpf(1) / k + d
            v = mp.re(Pz(u, 500))
            ck = v + mp.mpf(MU[k]) / k * mp.log(d)
            print("   k=%d d=%-7s  P(1/%d+d) + mu(%d)/%d log d = %s"
                  % (k, mp.nstr(d, 2), k, k, k, mp.nstr(ck, 22)))
        # closed-form sum  (2.2)
        s = mp.mpf(MU[k]) / k * (-mp.log(k))
        for m in range(1, 600):
            if m == k or MU[m] == 0:
                continue
            s += mp.mpf(MU[m]) / m * mp.log(abs(mp.zeta(mp.mpf(m) / k)))
        print("   k=%d  sum formula (2.2)                 = %s" % (k, mp.nstr(s, 25)))
    print("  => c_2 = 0.3612637113513285731110... ,  c_3 = -0.2217229742183624807503...")
    print("     (NB: kk-rh.md quotes 0.3612675, which is the d=1e-6 value, not the limit)")
    print()


# --------------------------------------------------------------------------- #
#  C2 : coefficients of the leading family
# --------------------------------------------------------------------------- #
def C2():
    print("=" * 78)
    print("C2.  Taylor coefficients of Gamma at 1/2 :  c_j = (-1)^j Gamma^(j)(1/2)/sqrt(pi)")
    print("=" * 78)
    c = gamma_taylor(mp.mpf(1) / 2, 12)
    g0 = mp.sqrt(mp.pi)
    print("   j        c_j                       Gamma^(j)(1/2) = (-1)^j sqrt(pi) c_j")
    for j in range(11):
        cj = (-1) ** j * math.factorial(j) * c[j] / g0
        print("  %2d   %-24s   %s" % (j, mp.nstr(cj, 20),
                                      mp.nstr((-1) ** j * g0 * cj, 20)))
    print()
    print("  closed forms  (g := Euler gamma, l := log 2):")
    print("     c_0 = 1")
    print("     c_1 = g + 2l")
    print("     c_2 = (g + 2l)^2 + pi^2/2")
    print("     c_3 = (g + 2l)^3 + (3 pi^2/2)(g + 2l) + 14 zeta(3)")
    print("  general:  Gamma(1/2+x)/sqrt(pi) = exp( sum_{n>=1} a_n x^n ),")
    print("            a_1 = -(g+2l),  a_n = (2^n - 1) zeta(n)/n  (n >= 2)")
    g = mp.euler; l = mp.log(2)
    chk = [(1, g + 2*l), (2, (g + 2*l) ** 2 + mp.pi ** 2 / 2),
           (3, (g + 2*l) ** 3 + 3 * mp.pi ** 2 / 2 * (g + 2 * l) + 14 * mp.zeta(3))]
    for j, v in chk:
        cj = (-1) ** j * math.factorial(j) * c[j] / g0
        print("     check j=%d : |closed - numeric| = %s" % (j, mp.nstr(abs(v - cj), 5)))
    print()


# --------------------------------------------------------------------------- #
#  C3 : smooth part I(t) against the leading family
# --------------------------------------------------------------------------- #
def C3():
    print("=" * 78)
    print("C3.  I(t) = int_2^inf e^{-t y^2} dy/log y  against")
    print("     t^{-1/2} sum_j (-1)^j Gamma^(j)(1/2) / L^{j+1},   L = log(1/t)")
    print("=" * 78)
    print("  t         L         j*   min term    rel.err(N=j*+1)  rel.err(N=3)  rel.err(N=5)")
    for t in ['1e-10', '1e-20', '1e-30', '1e-40', '1e-60']:
        t = mp.mpf(t)
        L = mp.log(1 / t)
        I = I_of_t(t)
        v, jstar, minterm = family(mp.mpf(1) / 2, L, mp.mpf(1), 90)
        # partial sums
        c = gamma_taylor(mp.mpf(1) / 2, 90)
        terms = [mp.e ** (L / 2) * (-1) ** j * math.factorial(j) * c[j] / L ** (j + 1)
                 for j in range(91)]
        ps = []
        s = mp.mpf(0)
        for x in terms:
            s += x
            ps.append(s)
        e3 = (ps[2] - I) / I
        e5 = (ps[4] - I) / I
        best = (ps[jstar] - I) / I
        print("  %-8s %8.3f  %3d  %10.3e   %12.3e     %10.3e    %10.3e"
              % (mp.nstr(t, 2), float(L), jstar, float(minterm), float(best), float(e3), float(e5)))
    print("  (min term = 2 sqrt(pi/L) (1+O(1/L));  j* = floor(L/2))")
    print()


# --------------------------------------------------------------------------- #
#  C4 : S(t) against the family expansion
# --------------------------------------------------------------------------- #
def C4():
    print("=" * 78)
    print("C4.  S(t) = sum_p e^{-t p^2}  against the families")
    print("     F_k(t) = (mu(k)/k) t^{-1/(2k)} sum_j (-1)^j Gamma^(j)(1/(2k)) / L^{j+1}")
    print("=" * 78)
    for t in ['1e-6', '1e-9', '1e-12', '1e-16']:
        t = mp.mpf(t)
        L = mp.log(1 / t)
        t0 = time.time()
        if t >= mp.mpf('1e-13'):
            S = S_direct(t)
            how = 'sieve'
        else:
            S = mp.re(S_mellin(t, T=40, h=mp.mpf('0.03'), K=22))
            how = 'Mellin'
        print("  t = %-7s  L = %9.4f   S(t) = %s   [%s, %.1fs]"
              % (mp.nstr(t, 2), float(L), mp.nstr(S, 20), how, time.time() - t0))
        tot = mp.mpf(0)
        for k in [1, 2, 3, 5, 6, 7]:
            a = mp.mpf(1) / (2 * k)
            coeff = mp.mpf(MU[k]) / k
            v, jstar, minterm = family(a, L, coeff, 40)
            Rprev = S - tot                    # residual before subtracting F_k
            tot += v
            print("      k=%d (%+5.3f) j*=%2d  F_k = %16s   R_{k-1}/F_k = %7.3f   R_k = S-sum_{<=k} = %13s"
                  % (k, float(coeff), jstar, mp.nstr(v, 9),
                     float(Rprev / v) if k != 1 else float('nan'), mp.nstr(S - tot, 8)))
        print()


# --------------------------------------------------------------------------- #
#  C5 : Mellin contour cross-check
# --------------------------------------------------------------------------- #
def C5():
    print("=" * 78)
    print("C5.  Mellin contour  (1/2 pi i) int_(1) Gamma(s) P(2s) t^{-s} ds  vs  direct sieve")
    print("=" * 78)
    for t, h, T in [('1e-6', '0.05', 36), ('1e-12', '0.04', 38)]:
        t = mp.mpf(t)
        t0 = time.time()
        Sm = mp.re(S_mellin(t, h=mp.mpf(h), T=T, K=24))
        Sd = S_direct(t)
        print("   t=%s  Mellin=%s  sieve=%s  |diff|=%.2e   (h=%s, T=%d, %.1fs)"
              % (mp.nstr(t, 2), mp.nstr(Sm, 18), mp.nstr(Sd, 18),
                 float(abs(Sm - Sd)), h, T, time.time() - t0))
    # stability of the contour integral in h at t = 1e-16
    t = mp.mpf('1e-16')
    a = mp.re(S_mellin(t, h=mp.mpf('0.04'), T=38, K=22))
    b = mp.re(S_mellin(t, h=mp.mpf('0.03'), T=40, K=22))
    print("   t=1e-16  h=0.04: %s   h=0.03: %s   |diff|=%.2e"
          % (mp.nstr(a, 18), mp.nstr(b, 18), float(abs(a - b))))
    print()


# --------------------------------------------------------------------------- #
#  C6 : full circle contrast
# --------------------------------------------------------------------------- #
def C6():
    print("=" * 78)
    print("C6.  full circle:  Theta(t) = sum_{n in Z} e^{-t n^2} = sqrt(pi/t) sum_{m in Z} e^{-pi^2 m^2/t}")
    print("=" * 78)
    for t in ['1e-2', '1e-4', '1e-6']:
        t = mp.mpf(t)
        Nn = int(12 / mp.sqrt(t)) + 10
        Th = mp.fsum([mp.e ** (-t * n * n) for n in range(-Nn, Nn + 1)])
        pois = mp.sqrt(mp.pi / t) * (1 + 2 * mp.e ** (-mp.pi ** 2 / t))
        print("   t=%-6s Theta=%s  Poisson=%s  |diff|=%.1e  (tail e^{-pi^2/t}=%.1e)"
              % (mp.nstr(t, 2), mp.nstr(Th, 18), mp.nstr(pois, 18),
                 float(abs(Th - pois)), float(mp.e ** (-mp.pi ** 2 / t))))
    print()
    print("   constant term:  sum_{n>=1} e^{-t n^2} = (1/2)sqrt(pi/t) - 1/2 + O(e^{-pi^2/t})")
    for t in ['1e-2', '1e-4']:
        t = mp.mpf(t)
        half = mp.fsum([mp.e ** (-t * n * n) for n in range(1, 4000)])
        print("     t=%-6s  sum_{n>=1} - (1/2)sqrt(pi/t) = %s   (-> zeta(0) = -0.5)"
              % (mp.nstr(t, 2), mp.nstr(half - mp.sqrt(mp.pi / t) / 2, 12)))
    print()
    print("   sum_{n>=1} n e^{-t n^2} = 1/(2t) - 1/12 + O(t)   (constant = zeta(-1))")
    for t in ['1e-2', '1e-3', '1e-4']:
        t = mp.mpf(t)
        s = mp.fsum([n * mp.e ** (-t * n * n) for n in range(1, 20000)])
        print("     t=%-6s  1/(2t)=%s  sum - 1/(2t) = %s" % (mp.nstr(t, 2),
              mp.nstr(1 / (2 * t), 10), mp.nstr(s - 1 / (2 * t), 12)))
    print()


# --------------------------------------------------------------------------- #
#  C7 : the table of kk-primes.md, and the k >= 2 families account for S - I
# --------------------------------------------------------------------------- #
def C7():
    print("=" * 78)
    print("C7.  the ratio 2 S(t) L / sqrt(pi/t) of kk-primes.md; and S(t) - I(t)")
    print("=" * 78)
    g = mp.euler; l = mp.log(2)
    print("   t        L       ratio_S=2SL/sqrt(pi/t)  ratio_I=2IL/sqrt(pi/t)  2*best partial sum")
    for t in ['1e-3', '1e-4', '1e-5', '1e-6', '1e-8', '1e-10', '1e-12']:
        t = mp.mpf(t); L = mp.log(1 / t)
        S = S_direct(t); I = I_of_t(t)
        c = gamma_taylor(mp.mpf(1) / 2, 40)
        terms = [(-1) ** j * math.factorial(j) * c[j] / (mp.sqrt(mp.pi) * L ** j) for j in range(41)]
        jstar = min(range(len(terms)), key=lambda j: abs(terms[j]))
        best = 2 * mp.fsum(terms[:jstar + 1])
        print("   %-7s %7.3f    %12.7f          %12.7f        %12.7f  (j*=%d)"
              % (mp.nstr(t, 2), float(L), float(2 * S * L / mp.sqrt(mp.pi / t)),
                 float(2 * I * L / mp.sqrt(mp.pi / t)), float(best), jstar))
    print()
    print("   (I(t)-S(t))/(t^{1/4} S(t))   [ -> Gamma(1/4)/(2 sqrt(pi)) = %.6f, up to O(1/L) ]"
          % float(mp.gamma(mp.mpf(1) / 4) / (2 * mp.sqrt(mp.pi))))
    for t in ['1e-4', '1e-6', '1e-9', '1e-12']:
        t = mp.mpf(t)
        print("     t=%-7s  %10.6f" % (mp.nstr(t, 2),
              float((I_of_t(t) - S_direct(t)) / (t ** (mp.mpf(1) / 4) * S_direct(t)))))
    print()
    print("   S(t) - I(t)  is accounted for by the k>=2 families  sum_{2<=k<=40} F_k(t):")
    print("   t         S(t)-I(t)          sum_{2<=k<=40} F_k      ratio")
    for t in ['1e-6', '1e-9', '1e-12']:
        t = mp.mpf(t); L = mp.log(1 / t)
        S = S_direct(t); I = I_of_t(t)
        tot = mp.mpf(0)
        for k in range(2, 41):
            if MU[k] == 0:
                continue
            v, _, _ = family(mp.mpf(1) / (2 * k), L, mp.mpf(MU[k]) / k, 40)
            tot += v
        print("   %-8s  %16s   %18s   %8.4f" % (mp.nstr(t, 2), mp.nstr(S - I, 12),
                                                mp.nstr(tot, 12), float((S - I) / tot)))
    print()


if __name__ == '__main__':
    t0 = time.time()
    C1(); C2(); C3(); C4(); C5(); C6(); C7()
    print("total wall time: %.1f s" % (time.time() - t0))
