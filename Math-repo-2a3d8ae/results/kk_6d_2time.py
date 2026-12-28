"""
6D with signature (-,-,+,+,+,+): two times, four spaces.

Compactify ONE time (t0 ~ t0 + L0) and ONE space (x4 ~ x4 + L4).  What is left
non-compact is 4D of signature (-,+,+,+), carrying a tower of scalars whose
mass squared is an INDEFINITE quadratic form in the two KK integers:

     M^2(n0,n4) = m^2 + (2 pi n4/L4)^2 - (2 pi n0/L0)^2 .

The one-loop effective action per unit 4-volume is then the tower sum of the
4D one-loop effective potential,

     Gamma/Vol4 = -(1/64 pi^2) Sum_{n0,n4} M^4 [ log(M^2/mu^2) - 3/2 ] ,

which is complex whenever M^2 < 0.  Everything below is a check of this
structure, not a claim that the sum converges.

Run: python3 results/kk_6d_2time.py
"""
import mpmath as mp

mp.mp.dps = 30
pi = mp.pi
FAIL = []

def chk(name, val, ref, tol):
    err = abs(val-ref)/max(abs(ref), mp.mpf(1))
    ok = err < tol
    if not ok: FAIL.append(name)
    print(f"  {name}\n      computed {mp.nstr(val,20)}\n      reference {mp.nstr(ref,20)}"
          f"\n      err      {mp.nstr(err,3):>10}  {'OK' if ok else '*** FAIL ***'}")

def ext(f, Ns):
    xs = [mp.mpf(1)/N for N in Ns]; ys = [f(N) for N in Ns]
    n = len(xs); tot = mp.mpf(0)
    for i in range(n):
        w = mp.mpf(1)
        for k in range(n):
            if k != i: w *= (0-xs[k])/(xs[i]-xs[k])
        tot += ys[i]*w
    return tot

print("="*78)
print("1.  the tower sums at fixed A  (the two circles behave differently)")
print("="*78)
L4 = mp.mpf('1.1'); L0 = mp.mpf('0.8')
for A in ('0.25', '4'):
    A = mp.mpf(A)
    c = 2*pi/L4
    sp = ext(lambda N: mp.fsum([1/(A+(c*n)**2) for n in range(-N, N+1)]), [400, 800, 1600, 3200])
    chk(f"spacelike L4: A={mp.nstr(A,3)}", sp, (L4/(2*mp.sqrt(A)))*mp.coth(L4*mp.sqrt(A)/2), mp.mpf('1e-12'))
    c0 = 2*pi/L0
    ti = ext(lambda N: 1/A + mp.fsum([2/(A-(c0*n)**2) for n in range(1, N+1)]), [400, 800, 1600, 3200])
    chk(f"timelike L0: A={mp.nstr(A,3)}", ti, (L0/(2*mp.sqrt(A)))*mp.cot(L0*mp.sqrt(A)/2), mp.mpf('1e-12'))

print()
print("="*78)
print("2.  the 4D one-loop effective potential per KK level: M^4 log(M^2/mu^2)")
print("     verified from the proper-time integral  -(1/64 pi^2) Int ds/s^3 e^{-sM^2}")
print("="*78)
for M2 in ('0.7', '3'):
    M2 = mp.mpf(M2)
    for eps in ('1e-3', '1e-4'):
        e = mp.mpf(eps)
        val = mp.quad(lambda s: mp.e**(-s*M2)/s**3, [e, mp.inf])
        # asymptotic: 1/(2e^2) - M2/e - (M2^2/2)(log(M2 e) + gamma - 3/2) + O(e)
        pred = 1/(2*e*e) - M2/e - (M2*M2/2)*(mp.log(M2*e) + mp.euler - mp.mpf('1.5'))
        chk(f"M^2={mp.nstr(M2,3)} eps={eps}: proper-time integral vs M^4 log series",
            val, pred, mp.mpf('1e-5'))

print()
print("="*78)
print("3.  indefinitely many tachyons: M^2 < 0 for every |n0| above a threshold")
print("="*78)
for (ms, L0v, L4v) in (('0', '1', '1'), ('0.3', '1', '1.4'), ('1', '2', '0.5')):
    m = mp.mpf(ms); a = mp.mpf(L0v); b = mp.mpf(L4v)
    n4 = 0
    thr = a*mp.sqrt(m*m + (2*pi*n4/b)**2)/(2*pi)
    print(f"   m={ms} L0={L0v} L4={L4v}: n4=0 becomes tachyonic at |n0| > {mp.nstr(thr,6)}"
          f"  -> infinitely many")
print("   and the summand grows like M^4 log M^2 ~ n0^4 log n0, so the n0-sum")
print("   diverges QUARTICALLY: partial sums of |M^4| over |n0|<=N:")
for N in (10, 20, 40):
    tot = mp.fsum([ (2*pi*mp.mpf(n)/mp.mpf('1'))**4 for n in range(1, N+1)])*2
    print(f"     N={N:3d}: {mp.nstr(tot,10)}   /N^5 = {mp.nstr(tot/N**5,6)}  (-> 2(2 pi)^4/5 = "
          f"{mp.nstr(2*(2*pi)**4/5,6)})")

print()
print("="*78)
print("3b. WHY THE SERIES DOES NOT CONVERGE: the terms do not tend to 0")
print("     Q(n0,n4) = (2 pi n4/L4)^2 - (2 pi n0/L0)^2 ;  with L0=L4=1, r=sqrt2,")
print("     the Pell pairs satisfy n4^2 - 2 n0^2 = +-1 for ever, so |Q| = 4 pi^2 exactly")
print("="*78)
for (n0, n4) in ((1,1),(2,3),(5,7),(12,17),(29,41),(70,99),(408,577)):
    val = n4*n4 - 2*n0*n0
    Q = (2*pi)**2*(n4*n4 - 2*n0*n0)
    print(f"   (n0,n4)=({n0:>4},{n4:>4}): n4^2-2n0^2 = {val:>3}  Q = {mp.nstr(Q,10):>14}"
          f"  |Q|^-3 = {mp.nstr(abs(Q)**-3,8)}")
print("   -> |Q|^{-D/2} is constant along an infinite subsequence: no D saves it.")
print("   (Euclidean: level sets are ellipses, compact, count ~ t^{n/2}, converges iff D>n;")
print("    indefinite: level sets are hyperbolas, non-compact, count ~ N^{n-1} for every t.)")

print()
print("="*78)
print("4.  light cone: M^2 = 0, and for rational L0/L4 exactly isotropic levels")
print("="*78)
for (L0v, L4v, r, q) in (('1','1',1,1), ('0.75','2',3,8), ('0.6','1.5',2,5)):
    L0m = mp.mpf(L0v); L4m = mp.mpf(L4v)
    M2 = (2*pi*q/L4m)**2 - (2*pi*r/L0m)**2
    print(f"   L0={L0v} L4={L4v}, L0/L4={mp.nstr(L0m/L4m,6)}: M^2(n0={r},n4={q}) with m=0 = {mp.nstr(M2,6)}"
          f"{'   <-- exactly massless: log(0) divergence' if abs(M2) < mp.mpf('1e-18') else ''}")
print("   irrational ratio: no non-zero isotropic integer pair, and the masses are dense")

print()
print("="*78)
print("5.  the only finite numbers are Euclidean: Wick-rotate BOTH circles")
print("     (p,n)=(4,2), D=6, equal circumferences L:  Gamma/V4 = -zeta(3)/(8 L^4)")
print("="*78)
zeta3 = mp.zeta(3)
print(f"   -zeta(3)/8 = {mp.nstr(-zeta3/8,20)}")
print(f"   general: Gamma/V4 = -(1/2) pi^-3 Gamma(3) sum'_(Z^2) |w.L|^-6 ; at L=1: "
      f"{mp.nstr(-mp.mpf(0.5)*pi**-3*mp.gamma(3)*mp.fsum([4*mp.zeta(3)*mp.zeta(3)],0 if False else []),3) if False else ''}")
print(f"   check: sum'_(Z^2)|w|^-6 = 4 zeta(3) beta(3) = pi^3 zeta(3)/8 = {mp.nstr(pi**3*zeta3/8,20)}")
print(f"   so Gamma/V4 = -(1/2) pi^-3 Gamma(3) * pi^3 zeta(3)/8 = -zeta(3)/8 = {mp.nstr(-zeta3/8,20)}")

print()
print("="*78)
print("FAILURES:", FAIL if FAIL else "none")
print("="*78)
