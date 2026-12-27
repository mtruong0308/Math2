#!/usr/bin/env python3
"""
Numerical adjudication of Theorem 13.1, Step 4  (member m8, swarm smxls1zqg)

Claim (rapidity.tex; the statement members m4/m7 formalised):

    Phi(T) = sum_{v in Chamber, eta v < T} Q(v)^{-3}  =  (T / Delta) * K + O(1),

    Chamber v : 1 <= v.2 and phi*v.2 < v.1,      Fund d : 1 <= d.2 and 2*d.2 <= d.1,
    A v = v.1 + phi*v.2,  X v = v.1 - phi*v.2,  Z v = A v / X v,  eta v = log(Z v)/2,
    Q v = v.1^2 - phi^2*v.2^2,   Qinf v = Q v + (X v)^2/sqrt5 = 2 phi Nform(v)/sqrt5,
    Nform v = v.1^2 - v.1 v.2 - v.2^2,   Delta = 2 log phi,   K = sum_{d in Fund} Qinf(d)^{-3}.

Structure of Phi: eta(m v) = eta(v) (Z is homogeneous of degree 0), so the sum is a staircase in T,
one step per ray, of height zeta(6)*Q(u)^{-3} for a ray representative u.  The step positions are
computed and compared with eta of the upper convergents of phi, which is where Q is smallest.

Also checked:
  A1 (m1): #{d in D : Nform d = N} <= sqrt(N)+1 for every N >= 1 in range;
  A3 (m3): |sum_{k<n} Q(M^k d)^{-3} - n*Qinf(d)^{-3}| <= C(d), C(d) = (3/(sqrt5 phi...) + 2)Q(d)^{-3}.

Run: python3 step4_numerics.py
"""
import numpy as np
from mpmath import mp, mpf, sqrt, log

mp.dps = 40
PHI  = (1 + sqrt(mpf(5))) / 2
PHI2 = PHI ** 2
S5   = sqrt(mpf(5))
DELTA = 2 * log(PHI)
INVS5 = 1 / S5
phif = float(PHI)
phif2 = phif * phif

ZETA6 = 1.01734306198444913971   # sum_{m>=1} m^-6

# ---------------------------------------------------------------- definitions
def Q_of(p, q):     return p * p - PHI2 * q * q
def Qinf_of(p, q):  return 2 * PHI * mpf(p * p - p * q - q * q) / S5
def eta_of(p, q):   return log((p + PHI * q) / (p - PHI * q)) / 2

def K_fund(P):
    """K = sum over Fund (= {q >= 1, 2q <= p}) of Qinf^{-3}, p <= P."""
    tot = 0.0
    for p in range(2, P + 1):
        q = np.arange(1, p // 2 + 1, dtype=np.float64)
        nf = p * p - p * q - q * q
        tot += float(((2.0 * phif / float(S5) * nf) ** -3).sum())
    return tot

def chamber_eta_weight(P):
    """all chamber points with p <= P: their eta and Q^{-3}, sorted by eta."""
    E, W = [], []
    for p in range(2, P + 1):
        qmax = int(np.floor((p - 1e-12) / phif))
        if qmax < 1:
            continue
        q = np.arange(1, qmax + 1, dtype=np.float64)
        pp = float(p)
        E.append(0.5 * np.log((pp + phif * q) / (pp - phif * q)))
        W.append(1.0 / (pp * pp - phif2 * q * q) ** 3)
    E = np.concatenate(E); W = np.concatenate(W)
    o = np.argsort(E)
    return E[o], np.cumsum(W[o])

def Phi_of(T, E, C):
    """sum over eta < T, from the sorted cumulative sums."""
    i = np.searchsorted(E, T, side='left')
    return float(C[i - 1]) if i > 0 else 0.0

def M(v):        return (2 * v[0] + v[1], v[0] + v[1])

# ---------------------------------------------------------------- main
if __name__ == '__main__':
    P = 6000
    K = K_fund(3000)
    slope = float(K / DELTA)
    print(f"phi   = {PHI}")
    print(f"Delta = 2 log phi = {DELTA}")
    print(f"K = sum_Fund Qinf^-3 = {K:.15f}")
    print(f"K/Delta              = {slope:.12f}\n")

    E, C = chamber_eta_weight(P)
    print(f"chamber points p <= {P}: {len(E)};   eta in [{E[0]:.5f}, {E[-1]:.3f}]\n")

    print("--- Step-4 residual on a fine grid -------------------------------------")
    Ts = np.arange(1.0, 8.001, 0.1)
    res = np.array([Phi_of(T, E, C) - slope * T for T in Ts])
    print(f"  T in [1,8];  residual Phi(T) - (T/Delta)K  in  [{res.min():+.6f}, {res.max():+.6f}]")
    print(f"  Phi(T)/T in [{min(Phi_of(T,E,C)/T for T in Ts):.6f}, {max(Phi_of(T,E,C)/T for T in Ts):.6f}]"
          f"   (limit claimed {slope:.6f})")
    print()
    print(f"{'T':>5} {'Phi(T)':>14} {'Phi/T':>9} {'residual':>11}")
    for T in [1.0, 1.2, 1.5, 2.0, 2.2, 3.0, 3.2, 4.0, 4.1, 5.0, 6.0, 7.0, 8.0]:
        v = Phi_of(T, E, C)
        print(f"{T:5.1f} {v:14.8f} {v/T:9.5f} {v-slope*T:+11.6f}")

    print("\n--- the steps of the staircase are the upper convergents of phi ---------")
    print(f"{'(p,q)':>12} {'Q':>12} {'zeta(6)Q^-3':>13} {'eta':>9} {'step size found':>16}")
    conv = [(2,1),(5,3),(13,8),(34,21),(89,55),(233,144),(610,377),(1597,987)]
    for (p, q) in conv:
        Qv = p * p - PHI2 * q * q
        et = float(eta_of(p, q))
        just = Phi_of(et + 1e-9, E, C) - Phi_of(et - 1e-9, E, C)
        print(f"{f'({p},{q})':>12} {float(Qv):12.6f} {ZETA6/float(Qv)**3:13.6f} {et:9.6f} {just:16.6f}")
    eta_c = [float(eta_of(p, q)) for (p, q) in conv]
    print(f"  spacings: {[round(eta_c[i+1]-eta_c[i], 6) for i in range(len(eta_c)-1)]}"
          f"   -> Delta = {float(DELTA):.6f}")

    print("\n--- A1 (m1): fibre bound #{d in D : Nform d = N} <= sqrt(N)+1 --------------")
    fib = {}
    for p in range(2, 3001):
        q = np.arange(1, p // 2 + 1, dtype=np.int64)
        for v in (p * p - p * q - q * q):
            fib[int(v)] = fib.get(int(v), 0) + 1
    viol = [(N, c) for N, c in fib.items() if N >= 1 and c > N ** 0.5 + 1]
    print(f"  N up to {max(fib)}; fibres computed: {len(fib)}; violations: {len(viol)};"
          f"  max fibre: {max(fib.values())};  max #/sqrt(N): {max(c/N**0.5 for N,c in fib.items() if N>=1):.4f}")

    print("\n--- A3 (m3): per-orbit tail with C(d) = (3/(sqrt5)(phi^4/(phi^4-1)) + 2) Q(d)^-3 ----")
    const = 3 / S5 * PHI ** 4 / (PHI ** 4 - 1) + 2
    worst = 0.0
    for (p0, q0) in [(2,1),(3,1),(5,2),(5,3),(7,2),(8,3),(13,8),(34,21),(100,61),(1000,617)]:
        d = (mpf(p0), mpf(q0))
        Qd, Qinf = Q_of(*d), Qinf_of(p0, q0)
        Cb = const / Qd ** 3
        loc = 0.0
        for T in [mpf(1), mpf(2), mpf(3), mpf(5), mpf(10), mpf(20)]:
            v, n = d, 0
            while float(eta_of(v[0], v[1])) < float(T) and n < 500:
                v = M(v); n += 1
            v, s = d, mpf(0)
            for _ in range(n):
                s += 1 / Q_of(v[0], v[1]) ** 3
                v = M(v)
            loc = max(loc, float(abs(s - n / Qinf ** 3) / Cb))
        worst = max(worst, loc)
        print(f"  d=({p0},{q0}): max |err|/C(d) over T in {{1,2,3,5,10,20}} = {loc:.4f}")
    print(f"  worst over all sampled d: {worst:.4f}   (<= 1 means the A3 bound holds)")
