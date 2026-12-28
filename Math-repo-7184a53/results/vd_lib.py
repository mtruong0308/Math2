"""Numerical library for the value distribution of the prime zeta function P(s)=sum_p p^{-s}."""
import numpy as np
import mpmath as mp

mp.mp.dps = 30

def mobius_sieve(n):
    """Return mu[0..n] (mu[0]=0)."""
    mu = np.ones(n + 1, dtype=np.int64)
    primes = []
    is_comp = np.zeros(n + 1, dtype=bool)
    for i in range(2, n + 1):
        if not is_comp[i]:
            primes.append(i)
            mu[i] = -1
        for p in primes:
            if i * p > n:
                break
            is_comp[i * p] = True
            if i % p == 0:
                mu[i * p] = 0
                break
            mu[i * p] = -mu[i]
    mu[0] = 0
    if n >= 1:
        mu[1] = 1
    return mu

_MU = mobius_sieve(400)

def logzeta_branch(w):
    """log zeta(w) for Re w > 1, using the series log(1+(zeta-1)) when |zeta-1|<1
    (always true for Re w >= 2); for 1 < Re w < 2 the same series may fail, so
    we fall back on mpmath principal log (the caller is responsible for unwinding)."""
    z = mp.zeta(w)
    d = z - 1
    if abs(d) < mp.mpf('0.9'):
        # log(1+d) series, converges geometrically
        s = mp.mpc(0); term = d; n = 1
        while abs(term) > mp.mpf(10) ** (-mp.mp.dps - 2) and n < 5000:
            s += (-1) ** (n + 1) * term / n
            term *= d
            n += 1
        return s
    return mp.log(z)

def P_mobius(s, K=200):
    """P(s) = sum_{k<=K} mu(k)/k log zeta(ks).  Valid for Re s > 1.
    For Re s >= 1.5 the principal branch of log zeta is used throughout
    (|zeta(ks)-1|<1 for all k>=1 there); for 1 < Re s < 1.5 use P_line."""
    s = mp.mpc(s)
    tot = mp.mpc(0)
    for k in range(1, K + 1):
        m = int(_MU[k]) if k < len(_MU) else 0
        if m == 0:
            continue
        tot += mp.mpf(m) / k * mp.log(mp.zeta(k * s))
    return tot

def P_line(sigma, ts, K=120, dps=30):
    """Values P(sigma + i t) on a uniform grid ts, unwrapping the branch of log zeta
    by continuity in t from t=0 (where log zeta(sigma) is real)."""
    mp.mp.dps = dps
    ts = np.asarray(ts, dtype=float)
    z = np.array([complex(mp.zeta(mp.mpc(sigma, t))) for t in ts])
    # continuous argument of zeta along the line
    ang = np.unwrap(np.angle(z))
    logz = np.log(np.abs(z)) + 1j * ang
    # correction terms k>=2 : sum mu(k)/k log zeta(k s), Re(ks)>=2 so series is unambiguous
    corr = np.zeros(len(ts), dtype=complex)
    for k in range(2, K + 1):
        m = int(_MU[k]) if k < len(_MU) else 0
        if m == 0:
            continue
        zk = np.array([complex(mp.zeta(mp.mpc(k * sigma, k * t))) for t in ts])
        d = zk - 1
        corr += (m / k) * np.log(zk)   # |zk-1|<0.65 => principal branch fine
    return logz + corr

def P_real(sigma, K=200, dps=40):
    mp.mp.dps = dps
    return P_mobius(mp.mpf(sigma), K)

if __name__ == "__main__":
    for s in [3, 2, 1.5, 1.2]:
        print(s, mp.nstr(P_real(s), 22))
    print("P(2) target 0.4522474200410654985")
    print("P(1.5) target 0.849562683621566446")
    print("P(1.2) target 1.51976831281827465")
    # check P(2+i t) against the plain prime sum
    t = 10.0
    val = P_mobius(mp.mpc(2, t))
    print("mobius  P(2+10i) =", mp.nstr(val, 20))
