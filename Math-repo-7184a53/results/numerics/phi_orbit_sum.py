"""The orbit sum of eq. (phisum) of the paper: the direct check of the general quadratic
formula at r = phi, i.e. at a ratio that is neither sqrt(D) nor a renormalisation of one.

At r = phi the form is Q(p,q) = p^2 - p q - q^2 (disc 5), the unit is eps = phi^2,
M = [[2,1],[1,1]].  M^{-1}(p,q) = (p-q, 2q-p) has second coordinate 2q-p, so M^{-1} leaves
the chamber {p > phi q, q >= 1} exactly when p/q >= 2; hence

    {p >= 2q, q >= 1, gcd(p,q) = 1}

meets every orbit of +-<M> in exactly one point (the first point of its ray), and with
p = 2q + t the invariant is  m = Q = q^2 + 3 q t + t^2,  gcd(p,q) = gcd(t,q).  So

    Sigma := sum_O m_O^{-3} = sum_{q>=1} sum_{t>=0, gcd(t,q)=1} (q^2+3qt+t^2)^{-3},

and the paper's claim is zeta(6) Sigma = zeta(3) L(3, chi_5) = 1.0275480117416704...

Tail bound (rigorous): q^2+3qt+t^2 >= q^2+t^2 for t >= 0, so
    sum_{q>Q} sum_t   <= (3 pi/8) sum_{q>Q} q^{-5} <= 3 pi / (32 Q^4),
    sum_{q<=Q} sum_{t>Q} <= Q int_Q^inf t^{-6} dt = 1/(5 Q^4),
total <= 0.4941 Q^{-4} = 3.1e-18 at Q = 20000.  The truncated sum is accumulated in
extended precision (numpy longdouble, pairwise), which is a check to ~1e-15, not a
certificate; the exact identity is Theorem 13.2's content and Appendix C's cross-check.
"""
import numpy as np
import mpmath as mp

mp.mp.dps = 30


def sigma(Q):
    """(sum_{q<=Q} sum_{t<=Q, gcd(t,q)=1} (q^2+3qt+t^2)^{-3}, number of terms)."""
    t = np.arange(Q + 1, dtype=np.int64)
    tot = np.longdouble(0)
    n = 0
    for q in range(1, Q + 1):
        m = (q * q + 3 * q * t + t * t).astype(np.float64)
        ok = np.gcd(t, q) == 1
        n += int(ok.sum())
        tot += np.sum((m[ok].astype(np.longdouble)) ** np.longdouble(-3))
    return tot, n


def L3chi5():
    """L(3, chi_5) by Hurwitz zeta.  mpmath.nsum gets this wrong in the 4th decimal."""
    z = mp.zeta
    f = mp.mpf(1) / 5
    return 5 ** -3 * (z(3, f) - z(3, 2 * f) - z(3, 3 * f) + z(3, 4 * f))


if __name__ == "__main__":
    print(f"{'Q':>7} {'pairs':>12} {'Sigma (truncated)':>22} {'tail bound':>11}")
    for Q in (200, 800, 3200, 12800, 20000):
        s, n = sigma(Q)
        print(f"{Q:7d} {n:12d} {float(s):22.16f} {0.4941 * Q**-4:11.1e}")
    S, n = sigma(20000)
    z6 = mp.zeta(6)
    zk = mp.zeta(3) * L3chi5()
    print()
    print("Sigma                 =", float(S))
    print("zeta(6) * Sigma       =", mp.nstr(z6 * mp.mpf(float(S)), 17))
    print("zeta(3) L(3, chi_5)   =", mp.nstr(zk, 17))
    print("difference            =", mp.nstr(z6 * mp.mpf(float(S)) - zk, 4))
    print("L(3, chi_5)           =", mp.nstr(L3chi5(), 17))
    print("zeta(6)/zeta(3) check : Sigma * zeta(6) / zeta(3) =", mp.nstr(mp.mpf(float(S)) * z6 / mp.zeta(3), 17))
