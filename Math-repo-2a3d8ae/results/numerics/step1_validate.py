"""Step 1: validate the exact reduction  Phi_r(T) = 2 sum_q W_q 1{delta_q > C_T q} + O(1)
by direct double summation, at phi and sqrt2, for small T (mpmath, high precision).

Phi_r(T) = 2 sum_q sum_{k>=0 : delta_q + k > C_T q} ((delta_q+k)(2 r q + delta_q+k))^{-3}
         = 2 sum_q W_q 1{delta_q > C_T q} + R,   |R| <= 2 zeta(3)^2 (2r)^{-3}.
"""
from mpmath import mp, mpf, exp, zeta
mp.dps = 30
import phi_core as pc

Z3 = zeta(3)
R_PHI = mpf('1.61803398874989484820458683436563811772030917980576')
R_SQ2 = mpf(2).sqrt()


def delta(rname, q):
    if rname == 'phi':
        return mpf(pc.ceil_qr_phi(q)) - q * R_PHI
    if rname == 'sqrt2':
        return mpf(pc.ceil_qr_sqrt2(q)) - q * R_SQ2
    raise ValueError


def run(rname, r, T, Q, K=200):
    C = 2 * r / (exp(2 * T) - 1)
    direct = mpf(0)
    wsum = mpf(0)
    for q in range(1, Q + 1):
        d = delta(rname, q)
        if d > C * q:
            term = 1 / (d * (2 * r * q + d)) ** 3
            direct += term
            wsum += term
        k0 = max(1, int(mp.floor(C * q - d)) + 1)
        for k in range(k0, k0 + K):
            u = d + k
            direct += 1 / (u * (2 * r * q + u)) ** 3
    return 2 * direct, 2 * wsum


if __name__ == "__main__":
    for rname, r in (('phi', R_PHI), ('sqrt2', R_SQ2)):
        print("r =", rname)
        for T in (2, 3, 4, 5, 6):
            C = 2 * r / (exp(2 * T) - 1)
            Q = int(1 / C)
            a, b = run(rname, r, T, Q)
            bound = 2 * Z3 ** 2 / (2 * r) ** 3
            print(f"  T={T} 1/C_T={Q} direct={mp.nstr(a,12)} Wsum={mp.nstr(b,12)}"
                  f" diff={mp.nstr(a-b,5)} bound={mp.nstr(bound,5)} Phi/T={mp.nstr(a/T,10)}")
