"""
Independent audit, stage 2: cone-restricted sums (kk-simul.md, kk-phi-lean.md),
rabidity envelope at phi and sqrt2, CTC/6D numbers (kk-ctc.md, kk-6d-2time.md).
Run: python3 audit_stage2.py
"""
import numpy as np
import mpmath as mp

mp.mp.dps = 30
pi = mp.pi
phi = (1 + np.sqrt(5))/2

def S_dimless(r, k, N, N4extra=4000):
    """sum_{n4 > k|n0|} (n4^2 - r^2 n0^2)^{-3}, n0 in [-N,N]"""
    tot = 0.0
    for n0 in range(-N, N+1):
        lo = int(np.floor(k*abs(n0))) + 1
        hi = int(np.ceil(k*N)) + N4extra
        n4 = np.arange(max(lo, 1), hi+1, dtype=np.float64)
        if n4.size == 0: continue
        q = (n4 - r*abs(n0))*(n4 + r*abs(n0))
        tot += float(np.sum(q**-3))
    return tot

print("="*78)
print("A. kk-simul.md: subcone sums at r=sqrt2 (dimensionless q = n4^2 - 2 n0^2)")
print("="*78)
r2 = np.sqrt(2)
Sinf = float(mp.zeta(6))
print("  S(infinity) dimensionless = zeta(6) =", mp.nstr(mp.zeta(6),16))
print("  S(infinity) physical L4^6/60480 (L4=sqrt2) =", mp.nstr(mp.mpf(2)**3/60480,16), "= 1/7560 =", 1/7560)
vals = {}
for k in (1.5, 1.6, 2.0, 3.0):
    a = S_dimless(r2, k, 300); b = S_dimless(r2, k, 500)
    vals[k] = b
    print(f"  k={k}: N=300 {a:.10f}  N=500 {b:.10f}  drift {abs(b-a):.2e}   (note: 1.2867126198 / 1.2857050687 / 1.0248599585 / 1.0183876301)")
# check note values
for k, ref in [(1.5,'1.2867126198'),(1.6,'1.2857050687'),(2.0,'1.0248599585'),(3.0,'1.0183876301')]:
    print(f"  k={k}: got {vals[k]:.10f} vs note {ref}  diff {abs(vals[k]-float(ref)):.2e}")

# jumps at 3/2, 10/7, 13/9
z6 = float(mp.zeta(6))
print("\n  staircase jumps 2 zeta(6)/(p^2-2q^2)^3:")
for (p,q) in ((3,2),(10,7),(13,9)):
    pred = 2*z6/(p*p-2*q*q)**3
    # compute jump by direct difference S(k-eps)-S(k+eps)
    kk = p/q; eps = 1e-4
    hi = S_dimless(r2, kk+eps, 400); lo = S_dimless(r2, kk-eps, 400)
    print(f"    {p}/{q}: jump {lo-hi:.10f}  predicted {pred:.10f}  ratio {(lo-hi)/pred:.10f}")

print("\n" + "="*78)
print("B. kk-phi-lean.md: golden ratio chamber, Phi(T), envelope, constants")
print("="*78)
phi_m = (1+mp.sqrt(5))/2
L3chi = mp.mpf(5)**(-3) * mp.fsum([{0:0,1:1,2:-1,3:-1,4:1}[a]*mp.zeta(3, mp.mpf(a)/5) for a in (1,2,3,4)])
z3 = mp.zeta(3)
a_eta = 5*mp.sqrt(5)/(8*phi_m**3*mp.log(phi_m))*z3*L3chi
Sigma_star = 5*mp.sqrt(5)/(8*phi_m**3)*z3*L3chi
print("  L(3,chi5)          =", mp.nstr(L3chi,22))
print("  zeta(3)L(3,chi5)   =", mp.nstr(z3*L3chi,22))
print("  a_eta(phi)         =", mp.nstr(a_eta,22), " (note 0.7044788044263496)")
print("  Sigma_* = 5sqrt5/(8phi^3) zeta3 L =", mp.nstr(Sigma_star,22), " (note 0.3390035311938)")
print("  5sqrt5/8 zeta3 L   =", mp.nstr(5*mp.sqrt(5)/8*z3*L3chi,22), " <- note's printed formula for Sigma_* (WRONG by phi^3)")
print("  a_eta*log(phi)     =", mp.nstr(a_eta*mp.log(phi_m),22))
print("  Sigma_*/(2 log phi)=", mp.nstr(Sigma_star/(2*mp.log(phi_m)),22), " = a_eta/2")
print("  5sqrt5/(2phi^3 logphi) =", mp.nstr(5*mp.sqrt(5)/(2*phi_m**3*mp.log(phi_m)),22))
print("  ratio [5sqrt5/(2phi^3 logphi)]/a_eta =", mp.nstr(5*mp.sqrt(5)/(2*phi_m**3*mp.log(phi_m))/a_eta,22))
print("  4/(zeta3 L(3,chi5))                  =", mp.nstr(4/(z3*L3chi),22))

# Direct Phi(T) = sum_{n0>=1, n4>phi n0/tanh T} (n4^2 - phi^2 n0^2)^{-3}
def Phi(T, Nmax=1200):
    th = np.tanh(T)
    tot = 0.0
    # for each n0>=1, n4 from floor(phi n0 / th)+1 to M(n0)
    for n0 in range(1, Nmax+1):
        lo = int(np.floor(phi*n0/th)) + 1
        hi = int(np.floor(phi*n0)) + 8000 + 6*n0
        if hi < lo: continue
        n4 = np.arange(lo, hi+1, dtype=np.float64)
        q = (n4 - phi*n0)*(n4 + phi*n0)
        tot += float(np.sum(q**-3))
    return tot

print("\n  direct Phi(T) (one sign n0>0) and comparison with T/(2logphi)*Sigma_*:")
for T in (2.0, 4.0, 6.0, 8.0, 10.0, 12.0, 16.0):
    P = Phi(T, 1200)
    pred = T/(2*np.log(phi))*float(Sigma_star)
    print(f"    T={T:5.1f}: Phi={P:.8f}  pred={pred:.8f}  diff={P-pred:+.6f}   Phi/T={P/T:.8f}  (a_eta/2={float(a_eta/2):.8f})")

# S(k) = zeta(6) + 2 Phi(artanh(phi/k)) and check |S - zeta6 - a_eta*T| <= 1.6
print("\n  S(k) = zeta(6)+a_eta*T+O(1) check (paper: |O(1)|<=1.6 for k>phi):")
for k in (1.7, 2.0, 2.5, 3.0, 5.0, 10.0):
    T = np.arctanh(phi/k)
    P = Phi(T, 1200)
    S = float(mp.zeta(6)) + 2*P
    print(f"    k={k:5.2f}: T={T:.6f}  S={S:.8f}  zeta6+a_eta T={float(mp.zeta(6))+float(a_eta)*T:.8f}  diff={S-float(mp.zeta(6))-float(a_eta)*T:+.5f}")

# Direct large-box behaviour of the chamber sum: slope vs ln N
print("\n  direct box sum S_box(N) = sum_{n4>phi|n0|, |n0|<=N} q^{-3}: increments vs ln N")
prev = None
for N in (100, 200, 400, 800, 1600):
    # sum n0 in [-N,N], n4 from floor(phi|n0|)+1 up to phi*N+8000
    tot = 0.0
    for n0 in range(-N, N+1):
        lo = int(np.floor(phi*abs(n0))) + 1
        hi = int(np.floor(phi*N)) + 8000
        n4 = np.arange(max(lo,1), hi+1, dtype=np.float64)
        q = (n4 - phi*abs(n0))*(n4 + phi*abs(n0))
        tot += float(np.sum(q**-3))
    if prev is not None:
        print(f"    N={N:5d}: S_box={tot:.8f}  delta={tot-prev[0]:.6f}  delta/ln2={ (tot-prev[0])/np.log(2):.6f}   (a_eta={float(a_eta):.6f})")
    else:
        print(f"    N={N:5d}: S_box={tot:.8f}")
    prev = (tot, N)

print("\n  Fibonacci-orbit-only slope (single coset): (2phi/sqrt5)^-3/logphi =", mp.nstr((2*phi_m/mp.sqrt(5))**(-3)/mp.log(phi_m),16))
print("  full amplitude / single-coset =", mp.nstr(a_eta / ((2*phi_m/mp.sqrt(5))**(-3)/mp.log(phi_m)),16), " = zeta(3)L(3,chi5)")

print("\n" + "="*78)
print("C. kk-ctc.md / kk-6d-2time.md spot checks")
print("="*78)
print("  gap at r=sqrt2 (L0=1): 2pi^2 =", mp.nstr(2*pi**2,12))
print("  Q at r=pi with (n0,n4)=(113,355): n4^2 - pi^2 n0^2 =", mp.nstr(mp.mpf(355)**2 - pi**2*mp.mpf(113)**2,12))
print("  Q at r=pi with (n0,n4)=(339,355): n4^2 - pi^2 n0^2 =", mp.nstr(mp.mpf(355)**2 - pi**2*mp.mpf(339)**2,12), " (note says 355/339)")
print("  (2,1) at r=phi: 4 - phi^2 =", mp.nstr(4 - phi_m**2,12), "= 2phi/sqrt5 - 1/(phi^4 sqrt5) =", mp.nstr(2*phi_m/mp.sqrt(5) - 1/(phi_m**4*mp.sqrt(5)),12))
print("  8pi^2/(phi sqrt5) =", mp.nstr(8*pi**2/(phi_m*mp.sqrt(5)),14), " 4pi^2/5(5-sqrt5) =", mp.nstr(4*pi**2/5*(5-mp.sqrt(5)),14))
print("  1/(2pi)^6 =", mp.nstr(1/(2*pi)**6,12), " |2pi^2|^-3 =", mp.nstr((2*pi**2)**(-3),12))
# rational r=2 dimensionless sum sum' (n4^2 - 4 n0^2)^-3
tot = 0.0
N=400
for n0 in range(-N, N+1):
    for n4 in range(-4*N-50, 4*N+51):
        if n4*n4 - 4*n0*n0 == 0: continue
        tot += (n4*n4 - 4*n0*n0)**-3
print("  dimensionless sum' (n4^2-4n0^2)^-3 (box 400):", f"{tot:.12f}", " 2^-9 =", 2**-9, " 1633 zeta(3)^2/1024 =", float(1633*mp.zeta(3)**2/1024))
