"""Exact-arithmetic machinery for r = phi (and sqrt2), used by the numerics.

Convention fixed by the problem's item (2):
  Phi_r(T) = 2*zeta(6) * sum over primitive p/q > r with p/q > r*coth(T) of (p^2-r^2 q^2)^{-3}
           = 2 * sum over ALL (p,q), q>=1, p-rq > C_T q, of (p^2-r^2 q^2)^{-3},
  C_T = 2r/(e^{2T}-1),
the second equality because sum_ALL = zeta(6) * sum_primitive (homogeneity of degree -6).

delta_q := ceil(q r) - q r  in (0,1);  W_q := (delta_q (2 r q + delta_q))^{-3}.
Then Phi_r(T) = 2 sum_q W_q 1{delta_q > C_T q} + R,  |R| <= 2 zeta(3)^2 (2r)^{-3}.
"""
from math import isqrt, sqrt, exp

PHI = (1.0 + sqrt(5.0)) / 2.0
SQ5 = sqrt(5.0)


def ceil_qr_phi(q):
    """exact ceil(q*phi) for integer q >= 1 (phi = (1+sqrt5)/2 irrational)."""
    u = isqrt(5 * q * q)          # u < q*sqrt5 < u+1
    return (q + u) // 2 + 1


def delta_phi(q):
    """delta = ceil(q phi) - q phi, computed from exact integers (no cancellation)."""
    p = ceil_qr_phi(q)
    N = 2 * p - q                 # N - q sqrt5 = 2 delta > 0
    num = N * N - 5 * q * q       # exact positive integer
    return num / (2.0 * (N + q * SQ5))


def ceil_qr_sqrt2(q):
    return isqrt(2 * q * q) + 1


def delta_sqrt2(q):
    p = ceil_qr_sqrt2(q)
    num = p * p - 2 * q * q       # exact positive integer
    return num / (p + q * sqrt(2.0))
