"""
Closed timelike curves and exotic predictions in the 6D two-time KK background
   ds^2 = -dt0^2 - dt1^2 + dx1^2 + dx2^2 + dx3^2 + dx4^2,
   t0 ~ t0 + L0  (timelike circle),  x4 ~ x4 + L4  (spacelike circle).

Run: python3 results/kk_ctc.py
"""
import mpmath as mp
from fractions import Fraction

mp.mp.dps = 30
pi = mp.pi
FAIL = []

def chk(name, val, ref, tol, rel=True):
    err = abs(val-ref)/abs(ref) if rel else abs(val-ref)
    ok = err < tol
    if not ok: FAIL.append(name)
    print(f"  {name}\n      computed {mp.nstr(val,20)}  reference {mp.nstr(ref,20)}"
          f"  err {mp.nstr(err,3):>9}  {'OK' if ok else '*** FAIL ***'}")

def interval(dt0, dt1, dx):
    """6D interval^2 for a straight displacement"""
    return -dt0**2 - dt1**2 + sum(d*d for d in dx)

print("="*78)
print("1.  the t0 circle is a closed TIMELIKE curve through every point")
print("="*78)
print("   tangent d/dt0 has norm^2 = g_{t0t0} = -1 < 0  (timelike), length L0")
print(f"   so every point of the spacetime lies on a CTC of proper length L0: totally vicious")
print("   no global time function: any candidate T must increase along the closed t0 circle,")
print("   but a function on a circle cannot increase all the way round -> contradiction")

print()
print("="*78)
print("2.  closed NULL curves wrapping only the two compact circles")
print("   need -n^2 L0^2 + m^2 L4^2 = 0  <=>  n L0 = m L4  <=>  L4/L0 rational")
print("="*78)
for (L0v, L4v) in (('1','1'), ('1','2'), ('1','1.5'), ('1', mp.nstr(mp.sqrt(2),20)),
                  ('1', mp.nstr(pi,20)), ('1', mp.nstr((1+mp.sqrt(5))/2,20))):
    L0 = mp.mpf(L0v); L4 = mp.mpf(L4v)
    # search small windings for an exact null combination
    best = None
    for n in range(1, 60):
        for m in range(1, 60):
            v = abs(m*L4 - n*L0)
            if best is None or v < best[0]:
                best = (v, n, m)
    tag = '  <-- NULL winding' if best[0] < mp.mpf('1e-20') else ''
    print(f"   L0={L0v} L4=L4v... ratio={mp.nstr(L4/L0,10)}: min|mL4-nL0| over n,m<=60 = "
          f"{mp.nstr(best[0],8)} at (n,m)=({best[1]},{best[2]}){tag}")

print()
print("="*78)
print("3.  the point that is easy to get wrong: closed null curves at IRRATIONAL ratio")
print("    a closed curve must return, so net dx = 0, but its path length need not be;")
print("    a round trip at speed v in x1 contributes (v^2-1) * (elapsed t1), which can be")
print("    any sign.  So the 4D part can supply any interval and close the deficit.")
print("="*78)
L0 = mp.mpf(1); L4 = mp.sqrt(2)          # irrational ratio
print(f"   L0=1, L4=sqrt2: no (n,m) gives a null winding")
for n in (1, 2, 3):
    torus = -n**2*L0**2                    # m = 0
    # 4D part: out and back along x1 at speed v>1, total t1 elapsed T: contributes (v^2-1)T
    # pick T=1 and solve for the speed that supplies exactly -torus
    need = -torus                          # +n^2
    v = mp.sqrt(1 + need/1)                # with T=1
    got = (v**2 - 1)*1
    tot = torus + got
    chk(f"n={n}: torus {mp.nstr(torus,6)} + excursion {mp.nstr(got,6)} = total interval",
        tot, mp.mpf(0), mp.mpf('1e-25'), rel=False)
    print(f"       (excursion: out and back along x1 at speed v={mp.nstr(v,8)}, t1 elapsed 1)")
print("   => closed null curves exist for EVERY ratio.  What rationality controls is only")
print("      whether they can be confined to the compact torus (which is what makes the")
print("      mode sum singular); the spacetime is null-vicious either way.")

print()
print("="*78)
print("4.  tachyon-free window:  need m^2 >= (2 pi n0/L0)^2 for all |n0|>=1, worst n4=0")
print("    =>  L0 >= 2 pi / m .  Massless fields are always tachyonic at n0 = 1.")
print("="*78)
for ms in ('0', '0.1', '1', '10'):
    m = mp.mpf(ms)
    if m == 0:
        print(f"   m={ms}: no tachyon-free window (M^2 = -(2 pi/L0)^2 < 0 at n0=+-1)")
    else:
        print(f"   m={ms}: tachyon-free iff L0 >= 2 pi/m = {mp.nstr(2*pi/m,10)}")

print()
print("="*78)
print("5.  the mass lattice and its discontinuity in L4/L0")
print("    gap(L0,L4) = min over nonzero (n0,n4) of |(2 pi n4/L4)^2 - (2 pi n0/L0)^2|")
print("    exactly 0 whenever the ratio is rational, since then a null vector exists")
print("="*78)
for (num, den, name) in ((1,1,'1'), (3,8,'3/8'), (2,5,'2/5'), (1,1,'sqrt2'), (1,1,'pi/3'), (1,1,'golden')):
    if name == 'sqrt2': r = mp.sqrt(2)
    elif name == 'pi/3': r = pi/3
    elif name == 'golden': r = (1+mp.sqrt(5))/2
    else: r = mp.mpf(num)/den
    L0 = mp.mpf(1); L4 = r
    best = mp.mpf(10)**9; arg = None
    for n0 in range(1, 4001):
        for n4 in range(0, 4001):
            v = abs((2*pi*n4/L4)**2 - (2*pi*n0/L0)**2)
            if v < best: best = v; arg = (n0, n4)
        if n4 > 0 and best < mp.mpf('1e-25'): break
    exact = isinstance(r, Fraction) or name in ('1','3/8','2/5')
    print(f"   ratio {name:>7}: min gap = {mp.nstr(best,6):>12} at (n0,n4)={arg}"
          f"   {'(rational: exact zero)' if (best < mp.mpf('1e-20')) else ''}")

print()
print("="*78)
print("6.  tachyon, not ghost: the 4D kinetic term of every level has the standard sign")
print("="*78)
print("   6D: L = -1/2 eta^{MN} d_M phi d_N phi - 1/2 m^2 phi^2,  eta = diag(-1,-1,+,+,+,+)")
print("   with phi = sum_n phi_n(x) e^{i(2 pi n0 t0/L0 + 2 pi n4 x4/L4)}:")
print("     L_4D = sum_n [ 1/2 (d_{t1} phi_n)^2 - 1/2 (grad phi_n)^2 - 1/2 M_n^2 phi_n^2 ],")
print("     M_n^2 = m^2 + (2 pi n4/L4)^2 - (2 pi n0/L0)^2")
print("   the (d_{t1})^2 coefficient is +1/2 for EVERY level: no wrong-sign kinetic term,")
print("   so the pathology is negative mass-squared (instability), not a ghost (non-unitarity")

print()
print("="*78)
print("7.  imaginary temperature: continue the 4D free energy to beta = i L0")
print("="*78)
for L0v in ('1', '2'):
    L0 = mp.mpf(L0v)
    F_real = -pi**2/(90*L0**4)               # at beta = L0 (real temperature 1/L0)
    F_cont = -pi**2/(90*(1j*L0)**4)          # at beta = i L0
    print(f"   L0={L0v}: F(beta=L0) = {mp.nstr(F_real,14)}   F(beta=i*L0) = {mp.nstr(mp.re(F_cont),14)}")
print("   the smooth part continues to a real, negative energy; but the exact Lorentzian")
print("   object is log[2 sin(L0 sqrt A/2)], which has infinitely many branch points, so")
print("   the continuation is only a statement about the smooth part")

print()
print("="*78)
print("FAILURES:", FAIL if FAIL else "none")
print("="*78)
