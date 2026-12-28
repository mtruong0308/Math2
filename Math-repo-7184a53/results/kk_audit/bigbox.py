import numpy as np
from math import log
phi = (1+np.sqrt(5))/2
def Sbox(N, K=60):
    n = np.arange(1, N+1, dtype=np.float64)
    theta = phi*n - np.floor(phi*n)
    tot = 0.0
    for k in range(1, K+1):
        # n4 = floor(phi n) + k ; n4 - phi n = k - theta
        q = (k - theta)*(2*phi*n + (k - theta))
        tot += float(np.sum(q**-3))
    return 2*tot  # both signs of n0
# note: n0=0 axis adds zeta(6) (independent of N); ignore constant
for N in (10**2, 10**3, 10**4, 10**5, 10**6, 10**7):
    s = Sbox(N)
    print(N, f"{s:.8f}", f"{s/np.log(N):.6f}")
print("a_eta =", 0.7044788044263496, " 1/(2 log phi) =", 1/(2*np.log(phi)), " a_eta*log(2) =", 0.7044788044263496*np.log(2))
# dyadic increments
prev=None
for N in (1000, 2000, 4000, 8000, 16000, 32000, 64000, 128000, 256000, 512000, 1024000):
    s = Sbox(N)
    if prev is not None:
        print(f"N={N:8d}: delta={s-prev:.5f}  delta/ln2={(s-prev)/np.log(2):.5f}")
    prev=s
