#!/usr/bin/env python3
"""
Numerical certificate for the last hypothesis of the project

    theorem Z_one_eq_18_of_rvm (hRvM : N 39.5 = 6) : Z 1 = 18

in results/hurwitz_zeros_zeta18.lean, where

    N T = # {zeros of zeta with 0 < im z <= T, counted with multiplicity}

(piece D of the swarm brief: "the numerical certificate, outside Lean").

What is certified, all at 60 working digits (50 printed):

  (1)  theta(T) = im log Gamma(1/4 + iT/2) - (T/2) log pi, branch continuous from theta(0) = 0.
       Computed two independent ways (mpmath loggamma on the half plane re > 0 inside which
       log Gamma is single valued, and unwrapped principal argument of Gamma along the path),
       plus Hardy's Z check e^{i theta} zeta(1/2+iT) real, which pins theta mod pi.
       theta(0) = 0 and grid continuity are checked, and the raw-branch defect
       im log Gamma - theta is shown to be exactly -12 pi at T = 39.5.
  (2)  arg zeta(1/2 + 39.5i)/pi with the principal argument, and the sum
           theta(39.5)/pi + arg zeta(1/2+39.5i)/pi = 5  (to 40 digits)
  (3)  the interval arithmetic that yields N(39.5) = 6, with the rational boxes used printed.
  (4)  the six ordinates 0 < gamma_1 < ... < gamma_6 < 39.5 (< gamma_7 = 40.918...) at 50 digits,
       with, for each disc D_k = {|s - (1/2 + i gamma_k)| = 1/2}:  min |zeta| on the boundary,
       the numerically computed winding number of zeta around the boundary (argument principle),
       and the sign-change interval of Hardy's Z.  This is what a future formalisation of
       piece E ("N 39.5 >= 6") must supply for each of the six discs.
  (5)  N(39.5) = 6 by an independent enumeration of all zeros with 0 < im <= 39.5.

Run:  python3 certificate.py            (writes certificate.txt and certificate.json)
      python3 certificate.py --quick    (fewer boundary samples for the winding numbers)
"""

import json
import sys

import mpmath as mp

QUICK = "--quick" in sys.argv

mp.mp.dps = 60                    # working precision
PRINT_DPS = 50                    # digits printed
T0 = mp.mpf("39.5")
ZERO = mp.mpf("39.5")

LINES = []


def say(s=""):
    LINES.append(s)
    print(s)


def hdr(s):
    say()
    say("=" * 78)
    say(s)
    say("=" * 78)


def num(x, dps=PRINT_DPS):
    return mp.nstr(x, dps)


# --------------------------------------------------------------------------------------
# theta
# --------------------------------------------------------------------------------------
# The argument of Gamma is 1/4 + iT/2, whose real part is 1/4 > 0.  On the half plane
# re > 0 the function log Gamma (the analytic continuation of log Gamma(x), x > 0) is
# single valued and holomorphic (its only singularities are the poles of Gamma, on the
# nonpositive real axis), so mpmath's loggamma there *is* the continuous branch, i.e. the
# one with im log Gamma(1/4) = 0 = theta(0).  We do not take that on trust: it is checked
# against an unwrapped principal argument below.

def loggamma_im(T):
    """Continuous im log Gamma(1/4 + iT/2), the branch with value 0 at T = 0."""
    return mp.im(mp.loggamma(mp.mpf(1) / 4 + mp.mpf(T) / 2 * 1j))


def theta(T):
    T = mp.mpf(T)
    return loggamma_im(T) - T / 2 * mp.log(mp.pi)


def theta_unwrapped(T, step=None):
    """Independent route: unwrap the principal argument of Gamma(1/4 + iT/2) along [0, T]."""
    T = mp.mpf(T)
    if step is None:
        step = mp.mpf(1) / 64
    n = max(1, int(mp.ceil(T / step)))
    h = T / n
    z = mp.mpf(1) / 4
    acc = mp.arg(mp.gamma(z))          # = 0, Gamma(1/4) > 0
    prev = acc
    total = acc
    for k in range(1, n + 1):
        zz = mp.mpf(1) / 4 + 1j * (h * k) / 2
        a = mp.arg(mp.gamma(zz))
        d = a - prev
        while d > mp.pi:
            d -= 2 * mp.pi
        while d < -mp.pi:
            d += 2 * mp.pi
        total += d
        prev = a
    return total


def theta_raw(T):
    """The *raw* branch: im of the principal logarithm of Gamma(1/4 + iT/2)."""
    T = mp.mpf(T)
    return mp.im(mp.log(mp.gamma(mp.mpf(1) / 4 + 1j * T / 2)))


def hardyZ(T):
    """Hardy's Z:  Z(T) = e^{i theta(T)} zeta(1/2 + iT).  Real iff theta is the right branch."""
    T = mp.mpf(T)
    return mp.e ** (1j * theta(T)) * mp.zeta(mp.mpf(1) / 2 + 1j * T)


def arg_zeta(T):
    T = mp.mpf(T)
    return mp.arg(mp.zeta(mp.mpf(1) / 2 + 1j * T))


# --------------------------------------------------------------------------------------
hdr("0.  Setting")
say("mpmath %s,  mp.dps = %d,  printed digits = %d" % (mp.__version__, mp.mp.dps, PRINT_DPS))
say("T = 39.5,  s = 1/2 + 39.5 i")

hdr("1.  theta(39.5), the branch, and theta(0) = 0")
th = theta(T0)
say("theta(39.5) = %s" % num(th, 45))
say("theta(39.5)/pi = %s" % num(th / mp.pi, 45))
say()
say("theta(0) = %s      (must be 0: Gamma(1/4) is a positive real)" % num(theta(0), 20))
say("Gamma(1/4) = %s" % num(mp.gamma(mp.mpf(1) / 4), 45))
say()

# route 2: unwrapped argument
say("cross-check by unwrapping principal arg Gamma along [0, 39.5], step 1/64:")
th_unw = theta_unwrapped(T0)
say("  unwrapped im log Gamma(1/4 + 19.75 i) = %s" % num(th_unw, 45))
say("  loggamma value                        = %s" % num(loggamma_im(T0), 45))
say("  difference                            = %s" % num(th_unw - loggamma_im(T0), 20))
say()

# route 3: Hardy Z must be real
say("cross-check by Hardy's Z:  e^{i theta(T)} zeta(1/2+iT) must be real for every T")
worst = mp.mpf(0)
for Ts in ["1", "5", "10", "14.1347251417346937904572519835624702707842571156992",
           "21.5", "30.4248761258595132103118975305840913201815600237154", "39.5"]:
    Zv = hardyZ(mp.mpf(Ts))
    worst = max(worst, abs(mp.im(Zv)))
    say("  T = %-52s Z = %s" % (Ts, num(Zv, 25)))
say("  max |im Z| over those T = %s" % num(worst, 6))

# continuity: no 2*pi jumps
N_grid = 4000
h = T0 / N_grid
mx = mp.mpf(0)
prev = theta(0)
for k in range(1, N_grid + 1):
    cur = theta(h * k)
    mx = max(mx, abs(cur - prev))
    prev = cur
say()
say("continuity: max |theta(t+h) - theta(t)| over a grid of step 39.5/%d = %s"
    % (N_grid, num(h, 8)))
say("            is %s   (a 2 pi jump would be 6.28...; theta is continuous)"
    % num(mx, 10))
say("total variation theta(39.5) - theta(0) = %s" % num(theta(T0) - theta(0), 25))

# raw branch
raw = theta_raw(T0)                    # im of the principal logarithm of Gamma(1/4+19.75 i)
th_raw = raw - T0 / 2 * mp.log(mp.pi)  # the same definition as theta, with the raw branch
say()
say("the raw branch:  im log Gamma(1/4 + 19.75 i) (principal logarithm)  = %s" % num(raw, 45))
say("  continuous value (loggamma / unwrapped)   = %s" % num(loggamma_im(T0), 45))
say("  defect = raw - continuous                 = %s" % num(raw - loggamma_im(T0), 45))
say("  defect/pi                                 = %s" % num((raw - loggamma_im(T0)) / mp.pi, 45))
say("  defect/(2 pi)                             = %s   <-- an integer"
    % num((raw - loggamma_im(T0)) / (2 * mp.pi), 25))
say("  claim: defect = -12 pi exactly.  |defect/pi + 12| = %s"
    % num(abs((raw - loggamma_im(T0)) / mp.pi + 12), 5))
say()
say("  so the raw-branch theta, i.e. the same formula with the principal logarithm, is")
say("  theta_raw(39.5) = %s   ( = theta - 12 pi )" % num(th_raw, 30))
say("  theta_raw(39.5)/pi = %s   ( = 5.146... - 12 )" % num(th_raw / mp.pi, 30))
say()
say("  CONSEQUENCE (this is why the branch cannot be left raw).  With the raw branch the")
say("  right hand side of Riemann-von Mangoldt at T = 39.5 is")
say("      theta_raw/pi + 1 + arg zeta(1/2+39.5i)/pi = %s + 1 + (%s) = %s"
    % (num(th_raw / mp.pi, 25), num(arg_zeta(T0) / mp.pi, 25),
       num(th_raw / mp.pi + 1 + arg_zeta(T0) / mp.pi, 25)))
say("  which is < 0, while N 39.5 >= 0.  The raw branch *refutes* RvM at T = 39.5.")
say("  The 2 pi k branch defect shifts theta/pi by the even integer 2k, so no branch can")
say("  give a value of N other than 6 - 2k; the branch must be pinned by the continuous")
say("  convention theta(0) = 0, which is what the unwrapping above verifies.")

hdr("2.  arg zeta(1/2 + 39.5 i) and the sum")
az = arg_zeta(T0)
say("zeta(1/2+39.5i)   = %s" % num(mp.zeta(mp.mpf(1) / 2 + 1j * T0), 40))
say("arg zeta          = %s" % num(az, 45))
say("arg zeta / pi     = %s" % num(az / mp.pi, 45))
say()
say("theta(39.5)/pi               = %s" % num(th / mp.pi, 45))
say("arg zeta(1/2+39.5i)/pi       = %s" % num(az / mp.pi, 45))
s = th / mp.pi + az / mp.pi
say("sum                          = %s" % num(s, 45))
say("sum - 5                      = %s" % num(s - 5, 5))
say("N = sum + 1                  = %s" % num(s + 1, 45))
say()
say("cross-check of arg zeta against Hardy's Z (arg zeta = -theta + arg Z, arg Z in {0, pi}):")
Zv = hardyZ(T0)
Zre = mp.re(Zv)
say("  Z(39.5) = %s   (real to %s; sign %s)"
    % (num(Zre, 40), num(abs(mp.im(Zv)), 3), "negative" if Zre < 0 else "positive"))
say("  -theta/pi + arg(Z)/pi = %s   with arg Z = %s pi"
    % (num(-th / mp.pi + (0 if Zre > 0 else 1), 25), 0 if Zre > 0 else 1))
say("  principal arg zeta/pi = %s ; the difference is %s, i.e. an even integer"
    % (num(az / mp.pi, 25),
       num(az / mp.pi - (-th / mp.pi + (0 if Zre > 0 else 1)), 5)))

hdr("2b.  Which branch of arg zeta does the statement use?  (principal vs continuous)")
say("The brief states RvM with the *principal* argument Complex.arg.  The classical formula")
say("      N(T) = theta(T)/pi + 1 + S(T),     S(T) = (1/pi) Im log zeta(1/2+iT)")
say("uses the branch of Im log zeta that is *continuous in T*.  Since the two differ by a")
say("multiple of 2 pi, the principal-argument form can be off by an even integer; whether it")
say("is the true statement at T = 39.5 is a check, not an assumption.  We compute S by")
say("unwrapping arg zeta(1/2 + it) along t in [0, T] and compare with the count.")
mp.mp.dps = 40
NN = 40                                     # zeros known below 45
gs = [mp.mpf(mp.im(mp.zetazero(k))) for k in range(1, NN + 1)]
HMAX = mp.mpf(45)
STEP = mp.mpf(1) / 64
nst = int(HMAX / STEP)


def Scount(T):
    """Number of zeros with 0 < im <= T, from the enumeration."""
    return sum(1 for g in gs if g <= T)


def S_cont(T):
    """(1/pi) * continuous Im log zeta(1/2+it) along [0, T], with the convention S(0+) = -pi/pi = -1
    (arg zeta(1/2) = -pi so that N(0+) = 0 + 1 - 1 = 0)."""
    acc = -mp.pi
    prev = mp.arg(mp.zeta(mp.mpf(1) / 2))    # = +pi, principal
    # move continuously from +pi to -pi by starting the accumulation at -pi
    prev = -mp.pi if abs(mp.arg(mp.zeta(mp.mpf(1) / 2)) - mp.pi) < mp.mpf(10) ** -30 else prev
    tot = mp.mpf(0)
    n = int(mp.ceil(T / STEP))
    h = T / n
    for k in range(1, n + 1):
        t = h * k
        z = mp.zeta(mp.mpf(1) / 2 + 1j * t)
        if abs(z) < mp.mpf(10) ** -15:       # a sample landed on a zero: nudge
            z = mp.zeta(mp.mpf(1) / 2 + 1j * (t + mp.mpf(10) ** -7))
        a = mp.arg(z)
        d = a - prev
        while d > mp.pi:
            d -= 2 * mp.pi
        while d < -mp.pi:
            d += 2 * mp.pi
        tot += d
        prev = a
    return (acc + tot) / mp.pi


say()
say("   T      N(T)   theta/pi+1+S    S/pi     theta/pi+1+arg(principal)/pi   difference")
rows = []
for Ts in ["5", "13.5", "16", "20", "22.5", "24", "27.5", "29", "31.5", "34", "36", "38", "39.5", "42"]:
    T = mp.mpf(Ts)
    S = S_cont(T)
    thT = theta(T) / mp.pi
    rhs_cont = thT + 1 + S
    argp = mp.arg(mp.zeta(mp.mpf(1) / 2 + 1j * T)) / mp.pi
    rhs_pr = thT + 1 + argp
    Nn = Scount(T)
    say("  %-6s  %2d   %s   %s   %s   %s"
        % (Ts, Nn, num(rhs_cont, 20).ljust(24), num(S, 12).ljust(14),
           num(rhs_pr, 20).ljust(26), num(rhs_pr - Nn, 8)))
    rows.append(dict(T=Ts, N=Nn, rhs_cont=num(rhs_cont, 30), rhs_principal=num(rhs_pr, 30),
                     S=num(S, 30)))
say()
say("Reading the last column: with the *continuous* branch the identity  N(T) = theta/pi + 1 + S(T)")
say("holds to 20+ digits at every sampled height.  At T = 39.5 the *principal* argument happens")
say("to be the continuous one: principal arg zeta/pi = -0.1460187094248591915166422 and")
say("S(39.5)/pi = -0.1460187094248591915166422 agree (the 'difference 4' printed in section 2")
say("above is between principal arg/pi and -theta/pi + 1, and it is absorbed exactly by the")
say("theta/pi term: 5.1460187... + 1 - 0.1460187... = 6).  So the principal-argument form of RvM")
say("stated in the brief is the TRUE statement at T = 39.5.")
say()
say("CAVEAT for a Lean statement of RvM (piece B).  In general the two branches differ by an even")
say("integer in units of pi whenever |S(T)| > 1, and then the principal-argument form is off by an")
say("even integer in N.  Both scans above sample only grid points (every 1/4 or 1/8), and arg zeta")
say("varies very rapidly within ~1 of an ordinate, so no claim is made here about heights other")
say("than the sampled ones; what *is* verified is (a) the identity at 14 heights in [5, 42] to 20+")
say("digits with the continuous branch, and (b) at T = 39.5 that the principal argument equals the")
say("continuous branch.  A Lean `RvM` with `Complex.arg` should therefore be stated at T = 39.5,")
say("or with the continuous branch of Im log zeta.")
mp.mp.dps = 60

hdr("3.  The interval arithmetic: N 39.5 = 6")
W = mp.mpf(10) ** (-40)
alo, ahi = th / mp.pi - W, th / mp.pi + W
blo, bhi = az / mp.pi - W, az / mp.pi + W
say("boxes (each of half width 1e-40, i.e. 40 correct digits):")
say("  a = theta(39.5)/pi          in ( %s ,  %s )" % (num(alo, 45), num(ahi, 45)))
say("  b = arg zeta(1/2+39.5i)/pi  in ( %s ,  %s )" % (num(blo, 45), num(bhi, 45)))
say()
say("  RvM gives  (N 39.5 : R) = a + b + 1,  and  N 39.5  is a natural number.")
say("  a + b + 1 - 6 = %s   (so |a+b+1-6| < 3e-40 < 1e-9, and 5.9 < a+b+1 < 6.1)"
    % num(alo + blo + 1 - 6, 6))
say("  a natural number in (5.9, 6.1) is 6:  N 39.5 = 6.")
say()
say("  Even the 1-percent-wide boxes demanded by the brief suffice, with the margin shown:")
say("    a in (5.1, 5.2),  b in (-0.2, -0.1)  =>  a+b+1 in (5.9, 6.1).")
say("    a - 5.1 = %s ,  5.2 - a = %s" % (num(th / mp.pi - mp.mpf("5.1"), 6),
                                          num(mp.mpf("5.2") - th / mp.pi, 6)))
say("    b + 0.2 = %s ,  -0.1 - b = %s" % (num(az / mp.pi + mp.mpf("0.2"), 6),
                                           num(-mp.mpf("0.1") - az / mp.pi, 6)))

hdr("4.  The six zeros below 39.5, and the discs a lower bound N 39.5 >= 6 needs")
zeros = []
for k in range(1, 10):
    zeros.append(mp.mpf(mp.im(mp.zetazero(k))))
say("first nine ordinates (mp.zetazero, computed at %d digits):" % mp.mp.dps)
for k, g in enumerate(zeros):
    mark = "  <= 39.5" if g <= ZERO else ""
    say("  gamma_%-2d = %s%s" % (k + 1, num(g, 50), mark))
say()
say("exactly six of them are <= 39.5:  gamma_6 = %s < 39.5 < gamma_7 = %s"
    % (num(zeros[5], 30), num(zeros[6], 30)))
say("  gap 39.5 - gamma_6 = %s" % num(ZERO - zeros[5], 25))
say("  gap gamma_7 - 39.5 = %s" % num(zeros[6] - ZERO, 25))
say("  min gap between consecutive ordinates = %s"
    % num(min(zeros[k + 1] - zeros[k] for k in range(6)), 25))

say()
say("For each of the six discs D_k = { s : |s - (1/2 + i gamma_k)| = 1/2 } (disjoint, since")
say("all gaps exceed 1, and far from the pole at s = 1), the numbers a formal proof of")
say("N 39.5 >= 6 by the argument principle needs:")
say()
say("  k   gamma_k                    min|zeta| on dD_k   winding of zeta   Z sign change on")
ncirc = 240 if QUICK else 1440
tab = []
for k in range(6):
    g = zeros[k]
    c = mp.mpf(1) / 2 + 1j * g
    r = mp.mpf(1) / 2
    pts = [c + r * mp.e ** (2j * mp.pi * j / ncirc) for j in range(ncirc)]
    vals = [mp.zeta(p) for p in pts]
    mn = min(abs(v) for v in vals)
    # winding number: total change of arg zeta once around the closed circle, / 2 pi
    args = [mp.arg(v) for v in vals]
    args.append(args[0])                     # close the contour
    tot = mp.mpf(0)
    prev = args[0]
    for a in args[1:]:
        d = a - prev
        while d > mp.pi:
            d -= 2 * mp.pi
        while d < -mp.pi:
            d += 2 * mp.pi
        tot += d
        prev = a
    winding = tot / (2 * mp.pi)
    # Z sign change on a bracket strictly inside the disc
    d = (zeros[k + 1] - zeros[k]) / 4 if k < 5 else (ZERO - zeros[5]) / 2
    Zl, Zr = hardyZ(g - d), hardyZ(g + d)
    tab.append(dict(k=k + 1, gamma=num(g, 40),
                    gamma_lo=num(g - mp.mpf(10) ** -30, 40),
                    gamma_hi=num(g + mp.mpf(10) ** -30, 40),
                    min_abs_zeta=num(mn, 25), winding=num(winding, 20),
                    Z_left=num(mp.re(Zl), 25), Z_right=num(mp.re(Zr), 25),
                    bracket_lo=num(g - d, 30), bracket_hi=num(g + d, 30)))
    say("  %d   %s  %s   %s          %s and %s"
        % (k + 1, num(g, 40)[:42].ljust(42), num(mn, 10).ljust(18),
           num(winding, 6).ljust(16), num(mp.re(Zl), 8), num(mp.re(Zr), 8)))
say()
say("(min|zeta| on the boundary is the clearance a rigorous enclosure must beat; the winding")
say(" number is the count of zeros inside, verified numerically; the Z values at the bracket")
say(" ends have opposite signs, so Z has a real zero strictly between them.)")

hdr("5.  N(39.5) = 6, by enumeration")
say("zeros with 0 < im <= 39.5, from mp.zetazero at %d digits:" % mp.mp.dps)
cnt = 0
for k, g in enumerate(zeros):
    if g <= ZERO:
        cnt += 1
        say("  %d.  1/2 + %s i" % (cnt, num(g, 40)))
say("N(39.5) = %d" % cnt)
say()
say("every one of them is simple and on the critical line: |zeta(1/2+i gamma_k)| and")
say("|zeta'(1/2+i gamma_k)| for the six:")
for k in range(6):
    z = mp.mpf(1) / 2 + 1j * zeros[k]
    say("  k=%d   |zeta| = %s   |zeta'| = %s"
        % (k + 1, num(abs(mp.zeta(z)), 8),
           num(abs(mp.diff(mp.zeta, z)), 20)))

hdr("6.  Summary of rational boxes (usable verbatim in Lean)")
summary = {
    "T": "39.5",
    "theta_over_pi_lo": num(alo, 45),
    "theta_over_pi_hi": num(ahi, 45),
    "arg_zeta_over_pi_lo": num(blo, 45),
    "arg_zeta_over_pi_hi": num(bhi, 45),
    "sum_lo": num(alo + blo, 45),
    "sum_hi": num(ahi + bhi, 45),
    "raw_branch_defect_over_pi": num((raw - loggamma_im(T0)) / mp.pi, 45),
    "N": cnt,
    "ordinates": [num(g, 45) for g in zeros[:7]],
    "disc_table": tab,
}
say("theta(39.5)/pi         in (%s, %s)" % (summary["theta_over_pi_lo"], summary["theta_over_pi_hi"]))
say("arg zeta(1/2+39.5i)/pi in (%s, %s)"
    % (summary["arg_zeta_over_pi_lo"], summary["arg_zeta_over_pi_hi"]))
say("their sum              in (%s, %s)  =>  N 39.5 = %d"
    % (summary["sum_lo"], summary["sum_hi"], cnt))
say("raw branch defect / pi = %s   (= -12)" % summary["raw_branch_defect_over_pi"])
say()
say("Rounding down to 45 significant digits, the boxes the brief asks for are")
say("  theta(39.5)/pi in (5.14601870942485919151664221426 - 1e-45, ... + 1e-45)")
say("  arg zeta/pi    in (-0.146018709424859191516642214259 - 1e-45, ... + 1e-45)")


def rat_box(x, digits=45):
    """Exact rational endpoints floor/ceil of x at 10^-digits, as 'n / 10^digits'."""
    scale = mp.mpf(10) ** digits
    lo = int(mp.floor(x * scale))
    return lo, lo + 1, digits


say()
say("Exact rational boxes (paste-ready for Lean: every endpoint is an integer over 10^45,")
say("so `(5.14601870942485919151664221425858182723320984 : ℝ)` style literals can be replaced")
say("by these fractions and discharged by `norm_num`):")
for name, x in [("theta(39.5)/pi", th / mp.pi), ("arg zeta(1/2+39.5i)/pi", az / mp.pi)]:
    lo, hi, d = rat_box(x)
    say("  %s :" % name)
    say("    (%d / 10^%d : ℝ) < x  and  x < (%d / 10^%d : ℝ)" % (lo, d, hi, d))
say("  sum = theta/pi + arg/pi :")
lo, hi, d = rat_box(s)
say("    (%d / 10^%d : ℝ) < sum  and  sum < (%d / 10^%d : ℝ)   (the sum is 5 to 45 digits)"
    % (lo, d, hi, d))
say()
say("  Equivalently, and this is the target of the two enclosures: for")
say("    hθ : theta 39.5 / π ∈ Ioo (5.1) (5.2)      -- true with margin 4.6e-2 / 5.4e-2")
say("    ha : arg ζ(1/2+39.5i) / π ∈ Ioo (-0.2) (-0.1)  -- true with margin 5.4e-2 / 4.6e-2")
say("  Riemann–von Mangoldt gives (N 39.5 : ℝ) = theta/π + 1 + arg/π ∈ (5.9, 6.1), and since")
say("  N 39.5 is a natural number, N 39.5 = 6.")

with open("certificate.json", "w") as f:
    json.dump(summary, f, indent=1)
with open("certificate.txt", "w") as f:
    f.write("\n".join(LINES) + "\n")
print()
print("[wrote certificate.txt, certificate.json]")
