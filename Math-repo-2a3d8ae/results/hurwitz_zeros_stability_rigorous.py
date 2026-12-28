#!/usr/bin/env python3
"""
Rigorous (interval-arithmetic) version of the Rouche certificate of
results/hurwitz_zeros_stability.md.

WHAT THIS PROVES.  With W' = [-12.5,2.5] x [-39.5,39.5] and Z(a) the number of zeros of
zeta(s,a) in W' counted with multiplicity:

        Z(a) = 27  for 1/2 <= a <= 0.55503479,      Z(a) = 18  for 0.9290625 <= a <= 1.

The proof is the chaining of Rouche steps of that note; here every inequality is certified
with arb ball arithmetic (Sage's ComplexBallField), so nothing is sampled without control.

HOW IT IS RIGOROUS.  Two ingredients.

 (1) BASE COUNTS.  Z(1) = 18: the 12 nontrivial zeros 1/2 +- i*gamma with
     gamma = 14.1347, 21.0220, 25.0109, 30.4249, 32.9351, 37.5862, and the 6 trivial zeros
     -2,...,-12.  The trivial zeros are classical (functional equation + Euler's formula).
     The nontrivial count is the Riemann-von Mangoldt formula at T = 39.5,

        N(39.5) = 1 + theta(39.5)/pi + S(39.5),   theta(T) = Im log Gamma(1/4+iT/2) - (T/2)log pi,
                                                  S(T) = (1/pi) Im log zeta(1/2+iT),

     with theta and zeta evaluated in ball arithmetic; |S| < 1/2 makes the branch of the
     logarithm unambiguous and pins N to the nearest integer.  Z(1/2) = 27 then follows from
     the exact factorization zeta(s,1/2) = (2^s-1) zeta(s): 18 + 8 (s = +-2*pi*i*k/log 2,
     k = 1..4) + 1 (s = 0).

 (2) THE ROUCHE STEPS.  For s on the boundary, zeta(s,a) is enclosed by Euler-Maclaurin in
     ball arithmetic with the explicit remainder bound of `hz` below.  A disc of radius r that
     contains a whole boundary segment gives enclosures valid on that segment, hence a rigorous
     upper bound for |zeta(s,a)-zeta(s,a0)|/|zeta(s,a0)| there; taking the max over a covering
     of the boundary bounds the supremum.  If that bound is < 1, Rouche (meromorphic form: both
     functions have the single simple pole s=1 inside W') gives Z(a) = Z(a0).

Run:  python3 results/hurwitz_zeros_stability_rigorous.py            (full, ~20-40 min)
      python3 results/hurwitz_zeros_stability_rigorous.py --quick    (coarse discs, ~3 min)
Requires SageMath (imported as a library) for arb ball arithmetic.
"""
import sys, time
from sage.all import ComplexBallField, RealBallField, I, pi, bernoulli, factorial, gamma

C = ComplexBallField(160)
R = RealBallField(160)
QUICK = '--quick' in sys.argv
N_EM, K_EM = 40, 30          # Euler-Maclaurin parameters (remainder < 1e-25 for Re s >= -12.5)

# ------------------------------------------------------------------ Hurwitz zeta in balls
# Two regimes.  For Re s >= -1.5: Euler-Maclaurin, where the terms are of the size of the value
# (no cancellation).  For Re s < -1.5: the Hurwitz functional equation
#   zeta(s,a) = Gamma(1-s)/(2 pi)^(1-s) [ e^(-pi i(1-s)/2) Li_{1-s}(e^{2 pi i a})
#                                        + e^(pi i(1-s)/2) Li_{1-s}(e^(-2 pi i a)) ],   Re s < 0,
# because on the left edge of W' the Euler-Maclaurin terms are ~1e20 while zeta ~1e10, and a
# disc of any useful radius would then straddle 0.  The functional equation is exact there and
# its ball width is relative, not absolute.
PI = R(pi)                                   # rigorous ball for pi

def hz_em(s, a, N=N_EM, K=K_EM):
    """Euler-Maclaurin, with |R_K| <= 2 zeta(2K+1)/(2 pi)^(2K+1) |(s)_{2K+1}| (N+a)^(-sigma-2K-1)/(sigma+2K+1)."""
    a = C(a); tot = C(0)
    for n in range(N):
        tot += (-s*(C(n)+a).log()).exp()
    y = C(N)+a; ly = y.log()
    tot += ((1-s)*ly).exp()/(s-1) + C(1)/2*((-s)*ly).exp()
    rising = s
    for k in range(1, K+1):
        if k > 1:
            rising = rising*(s+2*k-3)*(s+2*k-2)
        tot += C(bernoulli(2*k))/C(factorial(2*k))*rising*((-s-2*k+1)*ly).exp()
    sigma = R(s.real().lower()); mag = R(1)
    for j in range(2*K+1):
        mag *= R((s+j).abs().upper())
    rem = 2*R.zeta(2*K+1)/(2*PI)**(2*K+1)*mag*R(N+a.real().lower())**(-sigma-2*K-1)/(sigma+2*K+1)
    return tot.add_error(rem)

def _polylog(w, z, eps=1e-4):
    """Li_w(z) = sum_{n>=1} z^n n^{-w} for |z| = 1, Re w > 1; tail bounded by N^{1-Re w}/(Re w - 1)."""
    Rw = R(w.real().lower())
    assert float(Rw) > 1.0
    N = int(float((1/eps)**(1.0/(float(Rw)-1.0))) + 2)
    N = min(max(N, 60), 20000)
    tot = C(0)
    for n in range(1, N+1):
        tot += (z**n)*(-w*C(n).log()).exp()      # z**n, not an iterated product: repeated ball
    return tot.add_error(R(N)**(1-Rw)/(Rw-1))    # multiplication inflates the radius geometrically

def hz_fe(s, a, eps=1e-4):
    """Hurwitz functional equation (valid for 0 < a <= 1, Re s < 0)."""
    w = 1 - s
    z = (2*PI*C(a)*I).exp()
    L1 = _polylog(w, z, eps); L2 = _polylog(w, z.conjugate(), eps)
    pref = gamma(1-s)*(-(1-s)*(2*PI).log()).exp()
    return pref*((-I*PI*(1-s)/2).exp()*L1 + (I*PI*(1-s)/2).exp()*L2)

def hz(s, a):
    if float(R(s.real().lower())) < -1.5:
        return hz_fe(s, a)
    return hz_em(s, a)

# ------------------------------------------------------------------ base counts
def base_counts():
    """Riemann-von Mangoldt at T = 39.5, everything in balls.
       N(T) = 1 + theta(T)/pi + S(T),  theta(T) = Im log Gamma(1/4+iT/2) - (T/2) log pi,
       S(T) = (1/pi) arg zeta(1/2+iT) (continuous branch; |S| < 1/2 makes it the principal one)."""
    T = R(39.5)
    PI = R(pi); PIl = R(PI.lower()); PIu = R(PI.upper())
    th = (C(1)/4 + I*T/2).log_gamma().imag() - T/2*PI.log()
    th_lo = R(th.lower()); th_hi = R(th.upper())
    w = C(C(1)/2 + I*T).zeta()
    assert not w.contains_zero(), "zeta(1/2+iT) enclosure contains 0"
    lo = R(w.real().lower()); hi = R(w.real().upper())
    ilo = R(w.imag().lower()); ihi = R(w.imag().upper())
    assert lo > 0, "need Re zeta > 0 at T"
    # argument of every point of the rectangle [lo,hi] x [ilo,ihi]
    ang_lo = (ilo/hi).arctan(); ang_hi = (ihi/lo).arctan()
    N_lo = 1 + th_lo/PIu + ang_lo/PIl
    N_hi = 1 + th_hi/PIl + ang_hi/PIu
    return (th_lo, th_hi), (ang_lo, ang_hi), (N_lo, N_hi)

def ladder_zeros_nonzero():
    """the 9 extra zeros of zeta(s,1/2) in W' are s=0 and s=+-2*pi*i*k/log 2 (k=1..4);
       none of them is a zero of zeta, so Z(1/2) = Z(1) + 9 (disjointness)."""
    out = []
    for k in range(1, 5):
        z = 2*PI*C(k)/C(2).log()           # 2 pi k / log 2, a ball
        for sgn in (1, -1):
            w = (sgn*I*z).zeta()
            out.append((k, sgn, float(R(w.abs().lower())), not w.contains_zero()))
    w0 = C(0).zeta()
    out.append((0, 0, float(R(w0.abs().lower())), not w0.contains_zero()))
    return out

# ------------------------------------------------------------------ boundary and Rouche
X0, X1, Y0, Y1 = -12.5, 2.5, -39.5, 39.5
P = 2*((X1-X0) + (Y1-Y0))

def pt(t):
    t = float(t % P)
    w, hgt = X1-X0, Y1-Y0
    if t < w:      return C(X0+t) + I*C(Y0)
    t -= w
    if t < hgt:    return C(X1) + I*C(Y0+t)
    t -= hgt
    if t < w:      return C(X1-t) + I*C(Y1)
    t -= w
    return C(X0) + I*C(Y1-t)

def certify(a0s, a1s, h0=0.05, hmin=2e-5, damin=5e-5, target=R(0.95)):
    """2-D certificate for one step:  sup over s in dW' and a in [a0s,a1s] of
       |zeta(s,a)-zeta(s,a0s)| / |zeta(s,a0s)|  <  target.
    The boundary is covered by discs and the a-interval by subintervals; both are refined
    adaptively (arc first while it is longer than twice the a-interval) until the bound is
    below the target.  Returns (max bound, number of cells, min |zeta(.,a0s)| on dW')."""
    a0 = C(a0s); lo_a, hi_a = float(a0s), float(a1s)
    n0 = max(1, int(P/h0))
    stack = [(P*k/n0, P*(k+1)/n0, lo_a, hi_a) for k in range(n0)]
    worst = R(0); count = 0; minlo = R(1e9)
    while stack:
        u, v, al, ar = stack.pop()
        count += 1
        s = pt((u+v)/2).add_error((v-u)/2*1.0000001)
        ab = C((al+ar)/2).add_error((ar-al)/2*1.0000001)
        f0 = hz(s, a0)
        lo = R(f0.abs().lower())
        if lo > 0:
            b = R((hz(s, ab) - f0).abs().upper())/lo
            minlo = min(minlo, lo)
            if b < target:
                worst = max(worst, b)
                continue
        if (v-u) > hmin and (v-u) > 2.0*(ar-al):
            m = (u+v)/2; stack += [(u, m, al, ar), (m, v, al, ar)]
        elif (ar-al) > damin:
            m = (al+ar)/2; stack += [(u, v, al, m), (u, v, m, ar)]
        elif (v-u) > hmin:
            m = (u+v)/2; stack += [(u, m, al, ar), (m, v, al, ar)]
        else:
            return None, count, lo
    return worst, count, minlo

LADDER_UP = [('0.5','0.51'), ('0.51','0.5175'), ('0.5175','0.52875'), ('0.52875','0.5371875'),
             ('0.5371875','0.54984375'), ('0.54984375','0.554589844'), ('0.554589844','0.55503479')]
LADDER_DN = [('1.0','0.98'), ('0.98','0.96'), ('0.96','0.94'), ('0.94','0.93'), ('0.93','0.9290625')]

if __name__ == '__main__':
    t0 = time.time()
    print("Rigorous Rouche certificate for zeta(s,a) on W' = [-12.5,2.5] x [-39.5,39.5]")
    print("arb balls at %d bits, Euler-Maclaurin N=%d K=%d\n" % (C.precision(), N_EM, K_EM))

    (th_lo, th_hi), (alo, ahi), (Nlo, Nhi) = base_counts()
    PI = R(pi); PIl = R(PI.lower()); PIu = R(PI.upper())
    print("BASE COUNTS")
    print("   theta(39.5)/pi in [%s, %s]" % (th_lo/PIu, th_hi/PIl))
    print("   arg zeta(1/2+39.5i) in [%s, %s]  ->  S = (1/pi)arg in [%s, %s]"
          % (alo, ahi, alo/PIl, ahi/PIu))
    print("   N(39.5) = 1 + theta/pi + S in [%s, %s]   =>  N(39.5) = 6" % (Nlo, Nhi))
    assert 5.5 < float(Nlo) and float(Nhi) < 6.5, (Nlo, Nhi)
    print("   Z(1) = 2*6 + 6 = 18     (trivial zeros -2..-12 are classical)")
    lz = ladder_zeros_nonzero()
    assert all(ok for *_, ok in lz), lz
    print("   the 9 extra zeros of zeta(.,1/2) are not zeros of zeta: min |zeta| = %.3e  (k=+-1..+-4 and s=0)"
          % min(v for _, _, v, _ in lz))
    print("   Z(1/2) = 18 + 8 + 1 = 27   (zeta(s,1/2) = (2^s-1) zeta(s), the two zero sets disjoint)\n")

    print("ROUCHE STEPS   (a0 -> a over the whole cell dW' x [a0,a], rigorous sup bound,")
    print("               cells, min |zeta(.,a0)| on dW')")
    ok = True
    for ladder, lab in ((LADDER_UP, 'from a0=1/2'), (LADDER_DN, 'from a0=1')):
        print("  %s" % lab)
        for a0s, as_ in ladder:
            b, cnt, lo = certify(float(a0s), float(as_), h0=(0.2 if QUICK else 0.05))
            if b is None:
                print("   %s -> %s   FAILED (%s)" % (a0s, as_, "zero enclosure" if cnt else "no bound"))
                ok = False
            else:
                print("   %s -> %-11s sup <= %-14s %6d discs   min|zeta(.,a0)| >= %.3e"
                      % (a0s, as_, b, cnt, float(lo)), flush=True)
    print("\n%s   [%.0f s]" % ("ALL CELLS CERTIFIED" if ok else "SOME STEP FAILED", time.time()-t0))
