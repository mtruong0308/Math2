"""
Summing KK towers over compactified SPATIAL and TEMPORAL directions with
LORENTZIAN signature (-,+,...,+).

A spacelike circle enters the mode eigenvalues with +(2 pi n/L)^2, a timelike
one with -(2 pi n/L0)^2.  The tower sum is therefore a different function in
the two cases:

   Sum_{n in Z} log(A + (2 pi n/L )^2) = log[2 sinh(L  sqrt A/2)] + const
   Sum_{n in Z} log(A - (2 pi n/L0)^2) = log[2 sin (L0 sqrt A/2)] + const

hyperbolic (positive, exponentially growing) vs trigonometric (oscillatory,
periodic, with poles).  Physically: Tr e^{-beta H} vs Tr e^{i L0 H}.

Checked, in the differentiated form (converges like 1/n^2):

   Sum_{n in Z} 1/(A + (2 pi n/L )^2) = (L /(2 sqrt A)) coth(L  sqrt A /2)
   Sum_{n in Z} 1/(A - (2 pi n/L0)^2) = (L0/(2 sqrt A)) cot (L0 sqrt A /2)

Run: python3 results/kk_lorentz.py
"""
import mpmath as mp

mp.mp.dps = 30
pi = mp.pi
FAIL = []

def chk(name, val, ref, tol):
    err = abs(val - ref)/max(abs(ref), mp.mpf(1))
    ok = err < tol
    if not ok: FAIL.append(name)
    print(f"  {name}\n      computed {mp.nstr(val,22)}\n      reference {mp.nstr(ref,22)}"
          f"\n      err      {mp.nstr(err,3):>10}  {'OK' if ok else '*** FAIL ***'}")

def ext(f, Ns):
    """Lagrange extrapolation to 1/N = 0 (the sums converge like 1/N)"""
    xs = [mp.mpf(1)/N for N in Ns]
    ys = [f(N) for N in Ns]
    n = len(xs); tot = mp.mpf(0)
    for i in range(n):
        w = mp.mpf(1)
        for k in range(n):
            if k != i: w *= (0-xs[k])/(xs[i]-xs[k])
        tot += ys[i]*w
    return tot

print("="*78)
print("1.  SPACELIKE circle:  sum_n 1/(A+(2 pi n/L)^2) = (L/(2 sqrt A)) coth(L sqrt A/2)")
print("="*78)
for (L, A) in (('1.3','0.49'), ('1.3','4'), ('0.7','25')):
    L = mp.mpf(L); A = mp.mpf(A); c = 2*pi/L
    num = ext(lambda N: mp.fsum([1/(A+(c*n)**2) for n in range(-N, N+1)]),
              [400, 800, 1600, 3200, 6400])
    chk(f"L={mp.nstr(L,4)} A={mp.nstr(A,4)}", num,
        (L/(2*mp.sqrt(A)))*mp.coth(L*mp.sqrt(A)/2), mp.mpf('1e-13'))

print()
print("="*78)
print("2.  TIMELIKE circle:   sum_n 1/(A-(2 pi n/L0)^2) = (L0/(2 sqrt A)) cot(L0 sqrt A/2)")
print("="*78)
for (L0, A) in (('0.9','0.25'), ('0.9','1'), ('0.9','9'), ('2.1','3.5')):
    L0 = mp.mpf(L0); A = mp.mpf(A); c = 2*pi/L0
    f = lambda N: 1/A + mp.fsum([2/(A-(c*n)**2) for n in range(1, N+1)])
    num = ext(f, [400, 800, 1600, 3200, 6400])
    X = L0*mp.sqrt(A)/2
    chk(f"L0={mp.nstr(L0,4)} A={mp.nstr(A,4)} (L0 sqrt A/2 = {mp.nstr(X,4)})", num,
        (L0/(2*mp.sqrt(A)))*mp.cot(X), mp.mpf('1e-12'))
print("  poles where cot diverges: L0 sqrt A /2 = pi k, i.e. a mode exactly on the light cone")
for k in (1, 2, 3):
    A_p = (2*pi*k/mp.mpf('0.9'))**2
    print(f"    k={k}: A_pole = {mp.nstr(A_p,12)}   (L0 sqrt A /2 = {k} pi)")

print()
print("="*78)
print("3.  INTEGRATED tower sums (the forms the effective action uses)")
print("="*78)
def Ssp(A, L, N):
    A = mp.mpf(A); c = 2*pi/mp.mpf(L)
    return mp.fsum([mp.log(A+(c*n)**2) for n in range(-N, N+1)])
def Sti(A, L0, N):
    A = mp.mpf(A); c = 2*pi/mp.mpf(L0)
    return mp.fsum([mp.log(abs(A-(c*n)**2)) for n in range(-N, N+1)])
L = mp.mpf('1.3'); A0 = mp.mpf('1')
for A in ('0.49', '4'):
    A = mp.mpf(A)
    num = ext(lambda N: Ssp(A,L,N)-Ssp(A0,L,N), [5000, 20000, 80000])
    chk(f"spacelike: 2 log[sinh ratio], A={mp.nstr(A,4)}", num,
        2*mp.log(mp.sinh(L*mp.sqrt(A)/2)/mp.sinh(L*mp.sqrt(A0)/2)), mp.mpf('1e-12'))
L0 = mp.mpf('0.9')
for A in ('0.36', '2'):
    A = mp.mpf(A)
    num = ext(lambda N: Sti(A,L0,N)-Sti(A0,L0,N), [5000, 20000, 80000])
    chk(f"timelike (real part): 2 log|sin ratio|, A={mp.nstr(A,4)}", num,
        2*mp.log(abs(mp.sin(L0*mp.sqrt(A)/2)/mp.sin(L0*mp.sqrt(A0)/2))), mp.mpf('1e-12'))

print()
print("="*78)
print("4.  imaginary part: +i pi per unstable mode  (2 pi n/L0)^2 > A")
print("="*78)
for (A, L0v, N) in (('200','0.9',50), ('200','0.9',200), ('1e4','0.9',200)):
    A = mp.mpf(A); L0v = mp.mpf(L0v); c = 2*pi/L0v
    cnt = sum(1 for n in range(-N, N+1) if A-(c*n)**2 < 0)
    print(f"   A={mp.nstr(A,6)} N={N}: unstable modes {cnt}  ->  i pi * {cnt} = {mp.nstr(pi*cnt,10)}")
print("   count grows linearly in N: the number of tachyons is infinite (count ~ N)")

print()
print("="*78)
print("5.  Wick rotation: the timelike tower IS the spacelike tower at L = i L0")
print("="*78)
for A in ('0.36', '1', '2.25'):
    A = mp.mpf(A); Lw = mp.mpf('0.9'); B = mp.mpf('0.09')
    sp = 2*mp.log(mp.sinh(1j*Lw*mp.sqrt(A)/2)/mp.sinh(1j*Lw*mp.sqrt(B)/2))
    ti = 2*mp.log(mp.sin(Lw*mp.sqrt(A)/2)/mp.sin(Lw*mp.sqrt(B)/2))
    chk(f"A={mp.nstr(A,4)}: spacelike at L=i*L0 equals timelike at L0", sp, ti, mp.mpf('1e-22'))

print()
print("="*78)
print("6.  tachyonic spectrum; rational time/space ratio gives a closed null curve")
print("="*78)
for ms in ('0.1','1','5'):
    m = mp.mpf(ms); L0v = mp.mpf('1')
    print(f"   m={ms}, L0=1: unstable for |n0| > m L0/(2 pi) = {mp.nstr(m*L0v/(2*pi),6)}"
          f"  -> infinitely many levels")
for (L0v, Lv, r, q) in (('0.6','1.5',2,5), ('1.0','1.0',1,1), ('0.75','2.0',3,8), ('0.6','1.5',2,5)):
    L0m = mp.mpf(L0v); Lm = mp.mpf(Lv)
    Q = (2*pi*q/Lm)**2 - (2*pi*r/L0m)**2
    tag = '  <-- isotropic: closed null curve' if abs(Q) < mp.mpf('1e-18') else ''
    print(f"   L0={L0v} L={Lv}: Q(n0={r},n1={q}) = {mp.nstr(Q,6)}{tag}")

print()
print("="*78)
print("FAILURES:", FAIL if FAIL else "none")
print("="*78)
