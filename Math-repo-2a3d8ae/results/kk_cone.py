"""
Cone-restricted indefinite theta series for the 6D two-time KK tower.

The lattice sum the effective action needs is

   Z(s) = sum'_{n in Z^2} Q(n)^{-s},    Q(n0,n2) = (2 pi n2/L2)^2 - (2 pi n0/L0)^2,

an INDEFINITE form of signature (1,1).  The unrestricted sum diverges.  The
standard cure is to restrict to a cone on which Q has a definite sign.  This
script tests whether that cure works, by computing the sums for several cones
at two radius ratios.

Cones in the (n0,n2) plane (Q > 0 <=> |n2| > r|n0| with r = L2/L0):
   A    : n2 >  r|n0|        one chamber, Q > 0
   A_k  : n2 >  k r|n0|      nested sub-cones
   B    : n2 < -r|n0|        opposite chamber, Q > 0
   C    : |n2| < r|n0|       timelike chamber, Q < 0

FINDING.  The cone cures the divergence only for RATIONAL r.  For irrational r
there are infinitely many lattice points at a FIXED non-zero |Q| inside the
chamber (Pell-type: n2^2 - 2 n0^2 = 1 has infinitely many solutions), so the
cone sum still diverges, logarithmically.

Run: python3 results/kk_cone.py
"""
import numpy as np

PI = np.pi

def cone_sum(L0, L2, s, kind, N, k=1.0):
    """sum over the cone, n0 in [-N,N], n2 truncated where the tail is < 1e-18"""
    r = L2/L0
    n2max = int(2.0*r*N + 4000)
    tot = 0.0
    for n0 in range(-N, N+1):
        m = k*r*abs(n0)
        lo = int(np.floor(m)) + 1
        if kind == 'A':
            n2 = np.arange(max(lo, -n2max), n2max+1)
        elif kind == 'B':
            n2 = np.arange(-n2max, -lo+1)
        elif kind == 'C':
            hi = int(np.ceil(m) - 1)          # strict: |n2| < r|n0|, null vectors excluded
            n2 = np.arange(-hi, hi+1)
        elif kind == 'full':
            n2 = np.arange(-n2max, n2max+1)
        else:
            raise ValueError(kind)
        n2 = n2[n2 != 0] if n0 == 0 else n2
        if n2.size == 0:
            continue
        Q = (2*PI*n2/L2)**2 - (2*PI*n0/L0)**2
        if kind == 'C':
            Q = np.abs(Q)                     # Q < 0 there; |Q|^{-s} = (-1)^s Q^{-s}
        with np.errstate(divide='ignore', invalid='ignore'):
            term = Q.astype(float)**(-s)
        term = term[np.isfinite(term)]
        tot += float(np.sum(term))
    return tot

print("="*86)
print("1.  RATIONAL ratio  L2/L0 = 3/2 :  the cone works, each cone gives a number")
print("="*86)
L0, L2 = 1.0, 1.5
print(f" {'cone':<30}{'N=400':>15}{'N=800':>15}{'drift':>12}")
prev = {}
for kind, k, lab in (('A',1.0,'A   (chamber)'), ('A',2.0,'A_2 (sub-cone)'), ('A',3.0,'A_3 (sub-cone)'),
                     ('B',1.0,'B   (opposite chamber)'), ('C',1.0,'C   (timelike chamber)')):
    v4 = cone_sum(L0,L2,3,kind,400,k); v8 = cone_sum(L0,L2,3,kind,800,k)
    prev[(kind,k)] = v8
    print(f" {lab:<30}{v4:>15.10f}{v8:>15.10f}{abs(v8-v4):>12.1e}")
print()
A1 = prev[('A',1.0)]; A2 = prev[('A',2.0)]; A3 = prev[('A',3.0)]
Bv = prev[('B',1.0)]; Cv = prev[('C',1.0)]
print(f"   A - A_2 = {A1-A2:.10f}    A_2 - A_3 = {A2-A3:.10f}   (the shells between cones)")
print(f"   A - B   = {A1-Bv:.2e}   (zero by n2 -> -n2 symmetry, as it must be)")
print(f"   A + B + C = {A1+Bv+Cv:.10f}   = the full lattice with the null sublattice removed")

print()
print("="*86)
print("2.  IRRATIONAL ratio  L2/L0 = sqrt2 :  the cone does NOT work")
print("="*86)
L0, L2 = 1.0, np.sqrt(2)
print("   cone A, as the box grows:  a power-law tail would fall like N^-4,")
print("   a logarithmic divergence gives equal increments per doubling:")
print(f" {'N':>6}{'cone A':>16}{'increment':>14}{'cone C':>16}{'increment':>14}")
last = {}
for N in (250, 500, 1000, 2000, 4000):
    a = cone_sum(L0,L2,3,'A',N); c = cone_sum(L0,L2,3,'C',N)
    inc_a = '' if 'a' not in last else f"{a-last['a']:>14.2e}"
    inc_c = '' if 'c' not in last else f"{c-last['c']:>14.2e}"
    print(f" {N:>6}{a:>16.10f}{str(inc_a):>14}{c:>16.10f}{str(inc_c):>14}")
    last['a'], last['c'] = a, c
print("   the increments do not fall by 2^4=16 per doubling -> not convergent.")

print()
print("="*86)
print("3.  Why: Z-points on the hyperbola.  Solutions of |n2^2 - r^2 n0^2| <= 1")
print("="*86)
for (L2v, name) in ((1.5,'r = 3/2 (rational)'), (np.sqrt(2),'r = sqrt2 (Pell)')):
    print(f"   {name}")
    for N in (50, 500, 5000, 50000):
        n0 = np.arange(1, N+1); c = L2v*n0
        cand = np.concatenate([c-3, c-2, c-1, c, c+1, c+2, c+3])
        cand = np.round(cand)
        cnt = 0
        for n2 in np.unique(cand):
            if n2 < 1: continue
            cnt += int(np.sum(np.abs(n2*n2 - L2v*L2v*n0*n0) <= 1))
        tag = '  <- the NULL vectors (Q = 0), removed by any cone' if L2v==1.5 else ''
        print(f"      N={N:>6}: {cnt:>8}{tag}")
print("   rational: count grows like N, but they all sit at Q = 0, so a cone removes them,")
print("   irrational: count grows like log N at Q = const != 0, so NO cone removes them.")
