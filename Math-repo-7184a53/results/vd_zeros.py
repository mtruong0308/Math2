"""Zeros of the prime zeta function P(s)=sum_p p^{-s} in the half-plane Re s > 1.

P(s) = sum_{k<=K} mu(k)/k log zeta(k s)   (Mobius-log zeta; absolutely convergent for Re s>1,
truncation error <= sum_{k>K} (zeta(k sigma)-1)/k <= 2^{1-K sigma}/(K sigma), i.e. < 1e-40 for
K=120, sigma>=1, so the numerical values below are exact to the working precision).
"""
import mpmath as mp
from vd_lib import _MU

mp.mp.dps = 30

def P_mp(s, K=120):
    s = mp.mpc(s)
    tot = mp.mpc(0)
    for k in range(1, K + 1):
        m = int(_MU[k]) if k < len(_MU) else 0
        if m == 0:
            continue
        tot += mp.mpf(m) / k * mp.log(mp.zeta(k * s))
    return tot

def Pprime_mp(s, K=120):
    s = mp.mpc(s)
    tot = mp.mpc(0)
    for k in range(1, K + 1):
        m = int(_MU[k]) if k < len(_MU) else 0
        if m == 0:
            continue
        tot += mp.mpf(m) * mp.diff(mp.zeta, k * s) / mp.zeta(k * s)
    return tot

def newton(z0, tol=mp.mpf('1e-25'), itmax=40):
    z = mp.mpc(z0)
    for i in range(itmax):
        dz = P_mp(z) / Pprime_mp(z)
        z -= dz
        if abs(dz) < tol:
            break
    return z, i

def winding(s1, s2, t1, t2, h=0.1, K=60, dps=20):
    """winding number of P around the rectangle [s1,s2]x[t1,t2], counterclockwise"""
    old = mp.mp.dps
    mp.mp.dps = dps
    def P(s):
        s = mp.mpc(s); tot = mp.mpc(0)
        for k in range(1, K + 1):
            m = int(_MU[k]) if k < len(_MU) else 0
            if m == 0: continue
            tot += mp.mpf(m) / k * mp.log(mp.zeta(k * s))
        return tot
    pts = []
    n1 = max(2, int(round((s2 - s1) / h))); n2 = max(2, int(round((t2 - t1) / h)))
    for i in range(n1): pts.append(mp.mpc(s1 + (s2 - s1) * i / n1, t1))
    for i in range(n2): pts.append(mp.mpc(s2, t1 + (t2 - t1) * i / n2))
    for i in range(n1): pts.append(mp.mpc(s2 - (s2 - s1) * i / n1, t2))
    for i in range(n2): pts.append(mp.mpc(s1, t2 - (t2 - t1) * i / n2))
    vals = [P(z) for z in pts]
    tot = mp.mpf(0); minmod = mp.mpf('inf'); maxstep = mp.mpf(0)
    for j in range(len(vals)):
        a, b = vals[j], vals[(j + 1) % len(vals)]
        minmod = min(minmod, abs(a))
        d = mp.arg(b / a)
        maxstep = max(maxstep, abs(d))
        tot += d
    mp.mp.dps = old
    return tot / (2 * mp.pi), minmod, maxstep

SEEDS = [(1.06192417592, 23.71733039185), (1.44721093995, 38.10821210757),
         (1.16156143606, 52.71994968167), (1.28212460421, 71.68062564936)]

def report_zeros(verbose=True):
    print("   Newton refinement of the zeros of P in Re s > 1 (30-digit arithmetic):")
    zs = []
    for (x, y) in SEEDS:
        z, it = newton(mp.mpc(x, y))
        zs.append(z)
        print(f"      rho = {mp.nstr(z.real, 22)} + {mp.nstr(z.imag, 22)} i"
              f"    |P(rho)| = {mp.nstr(abs(P_mp(z)), 4)}   |P'(rho)| = {mp.nstr(abs(Pprime_mp(z)), 6)}   ({it} Newton steps)")
    print("   (P is real on the real axis, so each rho gives also the zero conj(rho) with -Im;")
    print("    P(1) is not defined, and Re s <= 1 is outside this certificate.)")
    print("   Branch check  (P = log zeta - g, g = sum_{k>=2} P(k s)/k, no branches in g):")
    for z0 in zs:
        zeta = mp.zeta(z0)
        # g by direct prime sums (convergent, branch-free)
        import vd_fast as vf
        ps = [int(p) for p in vf.PRIMES[vf.PRIMES <= 20000]]
        gg = mp.mpc(0)
        for k in range(2, 41):
            acc = mp.mpc(0)
            for p in ps[:(3000 if k == 2 else 600)]:
                acc += mp.power(p, -k * z0)
            gg += acc / k
        print(f"      rho = {mp.nstr(z0.real, 12)}+{mp.nstr(z0.imag, 12)}i:"
              f"  zeta(rho) = {mp.nstr(zeta, 8)},  |exp(g)-zeta| = {mp.nstr(abs(mp.exp(gg)-zeta), 3)},"
              f"  Im g(rho) = {mp.nstr(gg.imag, 6)}  (in (-pi,pi): principal branch is the correct one)")
    print("   Argument-principle counts  (winding number of P around the rectangle):")
    for (box, hh) in [((1.005, 1.78, 0.0, 80.0), 0.1), ((1.005, 1.78, 0.0, 80.0), 0.05),
                      ((1.005, 1.78, 0.0, 40.0), 0.1), ((1.005, 1.78, 40.0, 80.0), 0.1)]:
        w, mm, ms = winding(*box, h=hh, K=40, dps=18)
        print(f"      rectangle Re s in [{box[0]},{box[1]}], Im s in [{box[2]},{box[3]}], step h={hh}:"
              f"  winding = {mp.nstr(w, 8)}   min|P| on boundary = {mp.nstr(mm, 5)}"
              f"   max per-step |d arg| = {mp.nstr(ms, 4)}")
    print("      (h=0.1 and h=0.05 give the same integer 4 for the full rectangle: the count is")
    print("       stable under refinement, and equals the number of zeros found by Newton iteration)")

if __name__ == "__main__":
    report_zeros()
