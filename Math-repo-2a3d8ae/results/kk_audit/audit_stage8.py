import numpy as np, mpmath as mp
mp.mp.dps = 30
s2 = float(np.sqrt(2)); eps2 = 3+2*np.sqrt(2)

def A_of_N(N):
    # reps 1 <= n4 + n0 sqrt2 < 3+2sqrt2, q>0, |n0|<=N
    n0 = np.arange(-N, N+1, dtype=np.float64)
    x0 = n0*np.sqrt(2)
    # n4 in [ceil(1 - x0), ceil(eps2 - x0)-1] give x in [1, eps2)
    lo = np.ceil(1 - x0).astype(np.int64)
    hi = np.ceil(eps2 - x0).astype(np.int64) - 1
    tot = 0.0
    for i in range(len(n0)):
        if hi[i] < lo[i]: continue
        n4 = np.arange(lo[i], hi[i]+1, dtype=np.float64)
        q = n4*n4 - 2*n0[i]*n0[i]
        m = q > 0
        if np.any(m):
            tot += float(np.sum(q[m]**-3))
    return tot

print("sqrt2 orbit amplitude convergence A(N) = A_inf - c/N^2:")
vals=[]
for N in (50, 100, 200, 400, 800, 1600, 3200):
    a = A_of_N(N); vals.append((N,a)); print(f"  N={N:5d}: A={a:.12f}")
# Richardson in 1/N^2
for i in range(1,len(vals)):
    N1,a1 = vals[i-1]; N2,a2 = vals[i]
    extr = (a2*N2**2 - a1*N1**2)/(N2**2 - N1**2)
    print(f"  extrapolate {N1}->{N2}: {extr:.12f}")
print("  note A=1.15202784, a_eta=A/log(1+sqrt2)=1.307082328")
print("  A/log(1+sqrt2) from N=3200:", A_of_N(3200)/np.log(1+np.sqrt(2)))

print()
print("S(k) at r=sqrt2 vs zeta(6)+a_eta*artanh(r/k):")
a_eta = 1.307082328
z6 = float(mp.zeta(6))
def S_k(k, N=20000, K=80):
    n0 = np.arange(0, N+1, dtype=np.float64)
    tot = 0.0
    # n0=0 part: sum_{n4>=1} n4^-6 = zeta(6)
    # n0>=1: n4 > k n0, i.e. n4 = floor(k n0)+1 ... +K
    m = n0[1:]
    base = np.floor(k*m).astype(np.int64)
    for j in range(1, K+1):
        n4 = (base + j).astype(np.float64)
        q = (n4 - np.sqrt(2)*m)*(n4 + np.sqrt(2)*m)
        tot += float(np.sum(q**-3))
    return z6 + 2*tot
for k in (1.45, 1.47, 1.50, 1.55, 1.60, 1.70, 2.0):
    S = S_k(k)
    T = np.arctanh(np.sqrt(2)/k)
    print(f"  k={k:.2f}: T={T:.4f}  S={S:.5f}  zeta6+a_eta*T={z6+a_eta*T:.5f}  diff={S-z6-a_eta*T:+.4f}")
