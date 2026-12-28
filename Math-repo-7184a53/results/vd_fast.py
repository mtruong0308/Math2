"""Vectorised evaluation of P(sigma + i t) on a t-grid (complex128), + validation."""
import numpy as np
from math import factorial

def prime_sieve(n):
    s = np.ones(n + 1, dtype=bool); s[:2] = False
    for i in range(2, int(n**0.5) + 1):
        if s[i]:
            s[i*i::i] = False
    return np.nonzero(s)[0]

PRIMES = prime_sieve(400000)

# Bernoulli numbers B_2,...,B_24 and coefficients B_{2k}/(2k)!
_B = [1/6, -1/30, 1/42, -1/30, 5/66, -691/2730, 7/6, -3617/510, 43867/798,
      -174611/330, 854513/138, -236364091/2730, 8553103/6, -23749461029/870,
      8615841276005/14322]
_COEF = [_B[k] / factorial(2*(k+1)) for k in range(len(_B))]

def zeta_vec(sigma, t, m=14):
    """zeta(sigma + i t) for scalar sigma>0, array t.  Euler-Maclaurin, vectorised."""
    t = np.atleast_1d(np.asarray(t, dtype=float))
    s = sigma + 1j * t
    N = int(np.ceil(np.max(np.abs(t)) / np.pi)) + 20
    tot = np.zeros(len(t), dtype=complex)
    for n in range(1, N):
        tot += np.exp(-s * np.log(n))
    tot += N ** (1 - s) / (s - 1) + 0.5 * N ** (-s)
    fall = np.ones(len(t), dtype=complex)
    for k in range(1, min(m, len(_COEF)) + 1):
        if k == 1:
            fall = s
        else:
            j = 2 * k - 2
            fall = fall * (s + j - 1) * (s + j)
        tot += _COEF[k-1] * fall * N ** (-s - 2 * k + 1)
    return tot

def prime_tail(w, P):
    """sum_{p>P} p^{-w} ~ E_1((w-1) log P), asymptotic series."""
    z = (w - 1.0) * np.log(P)
    ser = np.ones_like(z, dtype=complex); term = np.ones_like(z, dtype=complex)
    for k in range(1, 25):
        term = term * (-k) / z
        ser = ser + term
    return np.exp(-z) / z * ser

def P_vec(sigma, ts, K=60, Pbig=400000, Psmall=20000, use_tail=True):
    """P(sigma+i t) = log zeta(s) - sum_{k>=2} P(k s)/k   (from log zeta(s)=sum_k P(ks)/k),
    on a UNIFORM fine t-grid (phase of zeta(s) unwrapped along the grid)."""
    ts = np.atleast_1d(np.asarray(ts, dtype=float))
    z = zeta_vec(sigma, ts)
    ang = np.unwrap(np.angle(z))
    lg = np.log(np.abs(z)) + 1j * ang
    R = np.zeros(len(ts), dtype=complex)
    pbig = PRIMES[PRIMES <= Pbig].astype(float)
    psmall = PRIMES[PRIMES <= Psmall].astype(float)
    for k in range(2, K + 1):
        ps = pbig if k == 2 else psmall
        P = Pbig if k == 2 else Psmall
        lp = np.log(ps)
        acc = np.zeros(len(ts), dtype=complex)
        step = max(1, int(3e7 // max(len(ps), 1)))
        for a in range(0, len(ts), step):
            tt = ts[a:a+step]
            acc[a:a+step] = np.exp(-k * sigma * lp[None, :] - 1j * k * tt[:, None] * lp[None, :]).sum(axis=1)
        if use_tail:
            acc += prime_tail(k * sigma + 1j * k * ts, P)
        R += acc / k
    return lg - R

if __name__ == "__main__":
    import mpmath as mp, sys
    mp.mp.dps = 30
    sys.path.insert(0, '.')
    from vd_lib import P_mobius
    print("--- zeta_vec accuracy ---")
    for sig in [1.01, 1.1, 1.5, 2.0]:
        for t in [0.0, 100.0, 1000.0, 5000.0]:
            a = zeta_vec(sig, np.array([t]), m=16)[0]
            b = complex(mp.zeta(mp.mpc(sig, t)))
            print(f"sig={sig} t={t:7.1f} diff={abs(a-b):.2e}")
    print("--- P_vec accuracy (fine grid, t = j*0.25) ---")
    ts = np.arange(0, 200.001, 0.25)
    for sig in [1.1, 1.5, 2.0]:
        v = P_vec(sig, ts)
        for idx in [0, 4, 40, 200, 800]:
            t = ts[idx]
            ref = complex(P_mobius(mp.mpc(sig, t), K=80))
            print(f"sig={sig} t={t:7.2f}  P_vec={v[idx]:.10f}  ref={ref:.10f}  diff={abs(v[idx]-ref):.2e}")
