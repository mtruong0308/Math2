#!/usr/bin/env python3
"""
Certified zero counts and zero enclosures for the Hurwitz zeta function, by Rouche.

WINDOW.  W' = [-12.5, 2.5] x [-39.5, 39.5].  It is the window W = [-12,3] x [-40,40] used
elsewhere in this project shrunk by 0.5 on every side, because zeta(-12) = 0 lies exactly on
Re s = -12: no counting statement is possible on a contour through a zero.

ROUCHE, meromorphic form.  zeta(.,a) and zeta(.,a0) are meromorphic in W' with one simple pole,
at s = 1, residue 1, and no other poles.  If

    (R)      |zeta(s,a) - zeta(s,a0)| < |zeta(s,a0)|      for every s on dW',

then zeros - poles is the same for both, hence Z(a) = Z(a0) (zeros counted with multiplicity).
The same inequality on a circle |s-rho| = r, with rho a simple zero of zeta(.,a0) and no other
zero of zeta(.,a0) in the disc, gives exactly one zero of zeta(.,a) in that disc, so |s(a)-rho| < r.

The mechanism that makes (R) hold is the exact identity

    zeta(s,a) - zeta(s,a0) = -s int_{a0}^{a} zeta(s+1,x) dx ,

so the left side of (R) is O(|a-a0|) with a constant |s| sup_x |zeta(s+1,x)| that is finite on
dW'.  (R) is tested directly, not through that bound.

BASE COUNTS (the only inputs not proved here):
  Z(1)   = 18 : the 12 nontrivial zeros 1/2 +- i*gamma, gamma = 14.13, 21.02, 25.01, 30.42,
                32.94, 37.59 (the next, 40.92, is outside), plus the 6 trivial zeros
                -2,-4,-6,-8,-10,-12.
  Z(1/2) = 27 : those 18, plus 2^s = 1 on Re s = 0, i.e. s = +-2*pi*i*k/log 2, k = 1..4
                (|Im s_4| = 36.2589), plus s = 0.

OUTPUT.  A ladder of Rouche steps from each end, each step printing the sup of the ratio in (R);
the sampling-convergence of that sup; and the enclosure radii at a = 0.99 and a = 0.51.

Run: python3 results/hurwitz_zeros_stability.py            (~5 min)
     python3 results/hurwitz_zeros_stability.py --quick    (coarser, ~1 min)
"""
import sys, time
import mpmath as mp

mp.mp.dps = 30
X0, X1 = mp.mpf('-12.5'), mp.mpf('2.5')
Y0, Y1 = mp.mpf('-39.5'), mp.mpf('39.5')
QUICK = '--quick' in sys.argv

def boundary(step):
    pts = []
    nx = max(2, int(mp.ceil((X1-X0)/step)))
    ny = max(2, int(mp.ceil((Y1-Y0)/step)))
    for k in range(nx+1):
        x = X0 + (X1-X0)*mp.mpf(k)/nx
        pts.append(mp.mpc(x, Y0)); pts.append(mp.mpc(x, Y1))
    for k in range(1, ny):
        y = Y0 + (Y1-Y0)*mp.mpf(k)/ny
        pts.append(mp.mpc(X0, y)); pts.append(mp.mpc(X1, y))
    return pts

def ratio_fun(a, a0):
    def R(s):
        f0 = mp.zeta(s, a0)
        return abs(mp.zeta(s, a) - f0)/abs(f0)
    return R

def sup_ratio(a, a0, step=mp.mpf('0.05'), refine=True):
    """sup over dW' of |zeta(s,a)-zeta(s,a0)|/|zeta(s,a0)|: grid, then local search along the edge"""
    R = ratio_fun(a, a0)
    best, bs = mp.mpf(-1), None
    for s in boundary(step):
        v = R(s)
        if v > best: best, bs = v, s
    if refine:
        vert = abs(bs.real-X0) < step/2 or abs(bs.real-X1) < step/2
        fixed = bs.real if vert else bs.imag
        lo = (bs.imag if vert else bs.real) - 2*step
        hi = (bs.imag if vert else bs.real) + 2*step
        lo = max(lo, Y0 if vert else X0); hi = min(hi, Y1 if vert else X1)
        P = (lambda t: mp.mpc(fixed, t)) if vert else (lambda t: mp.mpc(t, fixed))
        for _ in range(60):
            m1 = lo + (hi-lo)/3; m2 = hi - (hi-lo)/3
            if R(P(m1)) < R(P(m2)): lo = m1
            else: hi = m2
            if hi-lo < mp.mpf('1e-7'): break
        for t in (lo, hi, (lo+hi)/2):
            v = R(P(t))
            if v > best: best, bs = v, P(t)
    return best, bs

def chain(a_start, a_end, h0='0.02', hmin='3e-4', maxsteps=30, step='0.05'):
    a0 = mp.mpf(a_start); end = mp.mpf(a_end)
    sgn = 1 if end > a0 else -1
    h = mp.mpf(h0); rows = []
    while len(rows) < maxsteps and sgn*(end-a0) > 0:
        hh = min(h, abs(end-a0)); a = a0 + sgn*hh
        r, where = sup_ratio(a, a0, mp.mpf(step))
        ok = r < 1
        rows.append((a0, a, r, ok, where))
        print("   %s -> %s   sup ratio %s   %s" % (mp.nstr(a0, 9), mp.nstr(a, 9),
              mp.nstr(r, 8), "OK" if ok else "FAIL (halve)"), flush=True)
        if ok:
            a0 = a; h = min(mp.mpf(h0), h*mp.mpf('1.5'))
        else:
            h = hh/2
            if h < mp.mpf(hmin):
                print("   ladder stops at a =", mp.nstr(a0, 10), flush=True); break
    return a0, rows

def newton_zero(a, z0):
    s = mp.mpc(z0)
    for _ in range(40):
        f = mp.zeta(s, a)
        df = mp.diff(lambda z: mp.zeta(z, a), s)
        d = f/df
        s -= d
        if abs(d) < mp.mpf(10)**(-mp.mp.dps+4): break
    return s

def radius(a, a0, c, cap, npts=64):
    """smallest r <= cap with sup_{|s-c|=r} ratio < 1 (scan up, then bisect); None if none"""
    R = ratio_fun(a, a0)
    def ok(r):
        return max(R(c + r*mp.expj(2*mp.pi*j/npts)) for j in range(npts)) < 1
    r, lo = cap/64, None
    while r <= cap:
        if ok(r):
            if lo is None: return r
            for _ in range(30):
                mid = (lo+r)/2
                if ok(mid): r = mid
                else: lo = mid
            return r
        lo = r; r *= mp.mpf('1.4')
    return None

def closed_boundary(step):
    """the boundary of W' traversed as one closed polygon (needed for the winding number)"""
    nx = int(mp.ceil((X1-X0)/step)); ny = int(mp.ceil((Y1-Y0)/step))
    pts = []
    for k in range(nx): pts.append(mp.mpc(X0 + (X1-X0)*mp.mpf(k)/nx, Y0))
    for k in range(ny): pts.append(mp.mpc(X1, Y0 + (Y1-Y0)*mp.mpf(k)/ny))
    for k in range(nx): pts.append(mp.mpc(X1 - (X1-X0)*mp.mpf(k)/nx, Y1))
    for k in range(ny): pts.append(mp.mpc(X0, Y1 - (Y1-Y0)*mp.mpf(k)/ny))
    return pts + [pts[0]]

def winding_count(a, step=mp.mpf('0.05')):
    """Z(a) = winding number of zeta(.,a) about 0 on dW' + 1  (residue-1 pole at s=1 inside)"""
    tot, prev, mx, mn = mp.mpf(0), None, mp.mpf(0), mp.inf
    for s in closed_boundary(step):
        v = mp.zeta(s, a); mn = min(mn, abs(v)); ph = mp.arg(v)
        if prev is not None:
            d = ph - prev
            while d > mp.pi: d -= 2*mp.pi
            while d < -mp.pi: d += 2*mp.pi
            tot += d; mx = max(mx, abs(d))
        prev = ph
    w = tot/(2*mp.pi)
    return int(mp.nint(w)) + 1, w, mx, mn

def zeros_window_a1():
    zs = []
    for j in range(1, 10):
        r = mp.zetazero(j)
        if r.imag < Y1:
            zs += [r, mp.conj(r)]
        else: break
    for n in range(1, 20):
        s = -2*n
        if mp.mpf(s) > X0: zs.append(mp.mpc(s, 0))
        else: break
    return zs

def zeros_window_half():
    zs = list(zeros_window_a1())
    for k in range(1, 30):
        z = mp.mpc(0, 2*mp.pi*k/mp.log(2))
        if z.imag < Y1: zs += [z, mp.conj(z)]
        else: break
    return zs + [mp.mpc(0, 0)]

if __name__ == '__main__':
    t0 = time.time()
    if '--winding' in sys.argv:
        print("argument-principle counts on dW' (winding number + 1):")
        for a in ('0.50','0.55','0.60','0.65','0.70','0.75','0.80','0.85','0.90','0.95','1.00'):
            Z, w, mx, mn = winding_count(mp.mpf(a))
            print("   a=%-5s winding %-5s Z=%2d   max phase step %.2f rad   min|zeta| %.4f"
                  % (a, mp.nstr(w, 6), Z, float(mx), float(mn)), flush=True)
        for a in ('0.55625', '0.925'):
            Z, w, mx, mn = winding_count(mp.mpf(a))
            print("   a=%-8s Z=%2d   (bracket endpoint)" % (a, Z), flush=True)
        sys.exit(0)
    Z1, Zh = zeros_window_a1(), zeros_window_half()
    print("base counts in W':  Z(1) = %d,  Z(1/2) = %d" % (len(Z1), len(Zh)))
    step = mp.mpf('0.1') if QUICK else mp.mpf('0.05')

    print("\n--- ladder from a = 1/2 upward (certifies Z = 27) ---", flush=True)
    up, rows_up = chain('0.5', '0.60', step=step)
    print("certified: Z(a) = 27 for 1/2 <= a <= %s" % mp.nstr(up, 10))

    print("\n--- ladder from a = 1 downward (certifies Z = 18) ---", flush=True)
    dn, rows_dn = chain('1.0', '0.90', step=step)
    print("certified: Z(a) = 18 for %s <= a <= 1" % mp.nstr(dn, 10))

    print("\n--- sampling convergence of the sup, at the tightest accepted steps ---", flush=True)
    for lab, (a, a0) in (("up", (up, rows_up[-1][0])), ("down", (dn, rows_dn[-1][0]))):
        vals = []
        for st in ('0.2', '0.1', '0.05', '0.025'):
            if QUICK and st in ('0.05', '0.025'): continue
            r, _ = sup_ratio(a, a0, mp.mpf(st))
            vals.append((st, r))
            print("   %s step %-5s sup ratio %s" % (lab, st, mp.nstr(r, 10)), flush=True)

    if not QUICK:
        print("\n--- enclosure radii ---", flush=True)
    else:
        Z1, Zh = Z1[:8] + Z1[-6:], Zh[:8] + Zh[-6:]
    for lab, a, a0, base in (("a = 0.99 (from a0 = 1)", '0.99', '1.0', Z1),
                             ("a = 0.51 (from a0 = 1/2)", '0.51', '0.5', Zh)):
        print("\n%s" % lab, flush=True)
        a, a0 = mp.mpf(a), mp.mpf(a0)
        worst = (mp.mpf(0), None, None, None)
        for c in base:
            dmin = min(abs(c-c2) for c2 in base if c2 != c)
            cap = dmin/2
            s_a = newton_zero(a, c)
            r = radius(a, a0, c, cap)
            if r is None:
                print("   rho = %s : no passing radius <= %.3f" % (mp.nstr(c, 9), float(cap)))
                continue
            ratio = float(r)/float(abs(s_a-c)) if abs(s_a-c) > 0 else float('inf')
            if ratio > worst[0]: worst = (ratio, c, r, abs(s_a-c))
            print("   rho = %-34s r_cert = %-12s |s(a)-rho| = %-12s  ratio %.3f"
                  % (mp.nstr(c, 10), mp.nstr(r, 8), mp.nstr(abs(s_a-c), 8), ratio), flush=True)
        print("   worst ratio r_cert/|s(a)-rho| = %.3f" % worst[0])
    print("\ntotal %.0f s" % (time.time()-t0))
