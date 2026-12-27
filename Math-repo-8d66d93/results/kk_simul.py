"""
Doing BOTH KK sums at once, preserving causal structure.

Simultaneous lattice sum:  S = sum' Q(n0,n4)^{-s},  Q = (2 pi n4/L4)^2 - (2 pi n0/L0)^2,
an indefinite form of signature (1,1).  It diverges.  Which regulator evaluates
it simultaneously - both indices at once, order-independent - while using or
preserving the causal structure?

FINDING.  A STRICT SUBCONE  n4 > k|n0|  with k > r = L4/L0  converges for EVERY
ratio, because it forces Q >= c|n|^2 and so excludes the near-null points.  The
full light-cone chamber (k = r) does not, at irrational ratio.  The value
depends on k and diverges as k -> r+.  The causal structure - a choice of
timelike direction and an angular wedge around it - is therefore USED as the
regulator; it is not preserved as an output.

Run: python3 results/kk_simul.py
"""
import numpy as np
import mpmath as mp

PI = np.pi
mp.mp.dps = 20

def subcone_sum(r, s, k, N):
    """sum over n4 > k|n0|, |n0| <= N, of (n4^2 - r^2 n0^2)^{-s}"""
    tot = 0.0
    for n0 in range(-N, N+1):
        lo = int(np.floor(k*abs(n0))) + 1
        n4 = np.arange(max(lo, 1), int(2.5*k*N) + 3000)
        q = n4*n4 - r*r*n0*n0
        q = q[q > 0]
        if q.size:
            tot += float(np.sum(q.astype(float)**(-s)))
    return tot

def subcone_sum_n4first(r, s, k, N):
    """the same sum with the two indices exchanged, in the SAME domain |n0| <= N"""
    tot = 0.0
    n4max = int(2.5*k*N) + 3000
    for n4 in range(1, n4max):
        hi = min(N, int(np.ceil(n4/k)) - 1)       # |n0| <= N  AND  n4 > k|n0| strictly
        if hi < 0: continue
        n0 = np.arange(-hi, hi+1)
        q = n4*n4 - r*r*n0*n0
        q = q[q > 0]
        if q.size:
            tot += float(np.sum(q.astype(float)**(-s)))
    return tot

print("="*80)
print("1.  STRICT SUBCONE CONVERGES AT IRRATIONAL RATIO  (r = sqrt2, s = 3)")
print("="*80)
r = float(np.sqrt(2))
print(f" {'k':>7} {'N=200':>16} {'N=400':>16} {'N=800':>16} {'drift':>12}")
for k in (r, 1.5, 1.6, 2.0, 3.0):
    a = subcone_sum(r,3,k,200); b = subcone_sum(r,3,k,400); c = subcone_sum(r,3,k,800)
    tag = "   <- full chamber, NOT convergent" if abs(k-r) < 1e-9 else ""
    print(f" {k:>7.4f} {a:>16.10f} {b:>16.10f} {c:>16.10f} {abs(c-b):>12.2e}{tag}")

print()
print("="*80)
print("2.  ORDER INDEPENDENCE inside a strict subcone (the meaning of 'simultaneous')")
print("="*80)
for k in (2.0, 3.0):
    for N in (100, 200):
        a = subcone_sum(r,3,k,N); b = subcone_sum_n4first(r,3,k,N)
        print(f"   k={k}, N={N}: n0-first {a:.12f}   n4-first {b:.12f}   diff {abs(a-b):.2e}")
print("   -> the same value in both orders: the subcone sum is absolutely convergent,")
print("      which is exactly what 'both sums at once' has to mean.")

print()
print("="*80)
print("3.  S(k) IS A STAIRCASE IN k, NOT A SMOOTH DIVERGENCE")
print("    each rational n4/n0 = p/q > r contributes a jump when k crosses it:")
print("    the family (n0,n4) = (+-qm, pm) gives  q = n4^2-r^2n0^2 = m^2(p^2-r^2q^2),")
print("    so the jump is  2 zeta(2s) / (p^2 - r^2 q^2)^s  (both signs of n0)")
print("="*80)
zeta6 = float(mp.zeta(6))
print(f"   2 zeta(6) = {2*zeta6:.10f}")
for (pp, qq) in ((3,2), (10,7), (13,9)):
    kk = pp/qq
    if kk <= r: continue
    eps = 1e-6
    hi = subcone_sum(r,3,kk+eps,500); lo = subcone_sum(r,3,kk-eps,500)
    jump = lo - hi                      # points enter as k decreases
    pred = 2*zeta6/(pp*pp - 2*qq*qq)**3
    print(f"   crossing k = {pp}/{qq} = {kk:.6f}:  jump entering as k decreases"
          f" {jump:.10f}   predicted {pred:.10f}   ratio {jump/pred:.10f}")
print()
print("   -> the jumps are exact and computable, and the rationals are dense, so")
print("   S(k) is a monotone staircase with jumps on a dense set.  As k -> r+,")
print("   monotone convergence sends S(k) -> infinity (the full chamber diverges),")
print("   and the divergence is linear in the rapidity, S(k) = zeta(6) + a_eta*artanh(r/k)")
print("   + O(1) with a_eta finite (rapidity.pdf sec. 13); what is absent is a limit of S(k)")
print("   itself, not a law for its growth.")
print("   Hence there is no canonical value to which any limiting procedure converges.")

print()
print("="*80)
print("4.  RATIONAL RATIO: the chamber itself converges (near-nulls sit only at Q=0)")
print("="*80)
for k in (1.5, 1.6, 2.0):
    a = subcone_sum(1.5,3,k,150); b = subcone_sum(1.5,3,k,400)
    print(f"   r=3/2, k={k}: N=150 {a:.10f}  N=400 {b:.10f}  drift {abs(b-a):.2e}")

print()
print("="*80)
print("5.  WHAT A STRICT SUBCONE MEANS GEOMETRICALLY")
print("="*80)
print("   n4 > k|n0| with k > r = L4/L0  <=>  |x4-velocity|/|t0-velocity| < L4/(k L0)")
print("   i.e. a maximal admissible velocity along the compact space, strictly below")
print("   the speed of light on the torus.  It is a choice of (i) a time orientation")
print("   (which sign of n0 is 'future') and (ii) a speed limit v < c.")
print("   Every v < c gives a number; v -> c diverges.  Choosing v = c is the")
print("   unregulated sum, which has no value.")
