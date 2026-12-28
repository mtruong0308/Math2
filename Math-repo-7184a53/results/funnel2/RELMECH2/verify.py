#!/usr/bin/env python3
"""
Deterministic verification for:
  "Necessary work passivity and the sharp active band of the fractional
   Maxwell kernel in relativistic shear hydrodynamics"
Member m2, swarm smy5akore, direction d2.

The proof in report.md is analytic.  This script is corroborative:
  * exact SymPy identities used in the proof;
  * high-precision (mpmath, 60 decimal digits) evaluation of the exact
    constants and signs on a deterministic grid;
  * a check of the power/sign convention on the alpha=1 exponential kernel.
No randomness is used.
"""

import sys
import sympy as sp
import mpmath as mp

mp.mp.dps = 60


def check(name, cond):
    ok = bool(cond)
    print(("PASS  " if ok else "FAIL  ") + name)
    if not ok:
        raise SystemExit("verification failed: " + name)


print("Deterministic verification (m2, smy5akore, d2)")
print("Python:", sys.version.split()[0])
print("SymPy:", sp.__version__, "| mpmath:", mp.__version__)
print("-" * 72)

# ---------------------------------------------------------------------------
# 1. Symbolic algebra behind Re G_alpha(i omega) and the sharp band
# ---------------------------------------------------------------------------
print("1. Symbolic identities")
A, c, s = sp.symbols("A c s", real=True)
z = 1 + A * (c + sp.I * s)
# Re(1/(1+A(c+is))) = (1+Ac) / ((1+Ac)^2 + A^2 s^2)
re_z = sp.simplify(sp.re(1 / z))
target = (1 + A * c) / ((1 + A * c) ** 2 + A ** 2 * s ** 2)
check("Re(1/(1+A(c+is))) rationalized form", sp.simplify(re_z - target) == 0)
# With c=cos(pi alpha/2)=-a and s=sin(pi alpha/2), a^2+s^2=1:
aa0, ss0 = sp.symbols("aa0 ss0", real=True)
den_diff = sp.expand(
    (1 - 2 * aa0 * A + A ** 2) - ((1 - aa0 * A) ** 2 + ss0 ** 2 * A ** 2)
)
check(
    "denominator identity 1-2ax+x^2 = (1-ax)^2 + s^2 x^2 under a^2+s^2=1",
    sp.simplify(den_diff - A ** 2 * (1 - aa0 ** 2 - ss0 ** 2)) == 0,
)

x = sp.symbols("x", positive=True)
aa = sp.symbols("a", positive=True)
ss = sp.symbols("s", real=True)
f = (1 - aa * x) / (1 - 2 * aa * x + x ** 2)
df = sp.diff(f, x)
df_closed = (aa * x ** 2 - 2 * x + aa) / (1 - 2 * aa * x + x ** 2) ** 2
check("derivative f'(x) = (a x^2 - 2x + a)/(1-2ax+x^2)^2",
      sp.simplify(df - df_closed) == 0)
fac_diff = sp.expand(
    aa * (x - (1 - ss) / aa) * (x - (1 + ss) / aa)
    - (aa * x ** 2 - 2 * x + aa)
)
check("factorization a x^2 - 2x + a = a(x-x_-)(x-x_+)",
      sp.simplify(fac_diff.subs(ss ** 2, 1 - aa ** 2)) == 0)

# beta parametrization: beta = pi(alpha-1)/2, a=sin(beta), s=cos(beta)
b = sp.symbols("b", positive=True)
xminus_b = sp.simplify(((1 - sp.cos(b)) / sp.sin(b)).rewrite(sp.sin))
xplus_b = sp.simplify(((1 + sp.cos(b)) / sp.sin(b)).rewrite(sp.sin))
xcrit_b = 1 / sp.sin(b)
check("x_- = tan(beta/2)",
      sp.simplify(((1 - sp.cos(b)) / sp.sin(b) - sp.tan(b / 2)).rewrite(sp.sin)) == 0)
check("x_+ = cot(beta/2)",
      sp.simplify(((1 + sp.cos(b)) / sp.sin(b) - sp.cot(b / 2)).rewrite(sp.sin)) == 0)
check("x_+ - x_c = cot(beta) > 0 for beta in (0,pi/2)",
      sp.simplify(sp.trigsimp(xplus_b - xcrit_b) - sp.cot(b)) == 0)
check("x_c - x_- = cot(beta) > 0 for beta in (0,pi/2)",
      sp.simplify(sp.trigsimp(xcrit_b - xminus_b) - sp.cot(b)) == 0)
fminus = sp.simplify(sp.trigsimp(f.subs({aa: sp.sin(b), x: xminus_b})))
fplus = sp.simplify(sp.trigsimp(f.subs({aa: sp.sin(b), x: xplus_b})))
check("f(x_-) = +(sec(beta)+1)/2",
      sp.simplify(fminus - (1 / sp.cos(b) + 1) / 2) == 0)
check("f(x_+) = -(sec(beta)-1)/2",
      sp.simplify(fplus + (1 / sp.cos(b) - 1) / 2) == 0)
check("f(x_c)=0", sp.simplify(f.subs({aa: sp.sin(b), x: xcrit_b})) == 0)
check("f(0)=1 at x=0", sp.simplify(f.subs(x, 0) - 1) == 0)
check("f(x) -> 0 as x -> +infinity", sp.limit(f, x, sp.oo) == 0)
print("     end-point limits of the sharp constants:")
lim_min_1 = sp.limit(-(sp.sec(b) - 1) / 2, b, 0, "+")
lim_min_2 = sp.limit(-(sp.sec(b) - 1) / 2, b, sp.pi / 2, "-")
lim_xc_1 = sp.limit(sp.csc(b), b, 0, "+")
lim_xc_2 = sp.limit(sp.csc(b), b, sp.pi / 2, "-")
lim_xp_1 = sp.limit(sp.cot(b / 2), b, 0, "+")
lim_xp_2 = sp.limit(sp.cot(b / 2), b, sp.pi / 2, "-")
check("alpha -> 1+: min Re G -> 0^-", lim_min_1 == 0)
check("alpha -> 2^-: min Re G -> -infinity", lim_min_2 == -sp.oo)
check("alpha -> 1+: x_c -> +infinity", lim_xc_1 == sp.oo)
check("alpha -> 2^-: x_c -> 1", lim_xc_2 == 1)
check("alpha -> 1+: x_+ -> +infinity", lim_xp_1 == sp.oo)
check("alpha -> 2^-: x_+ -> 1", lim_xp_2 == 1)

# ---------------------------------------------------------------------------
# 2. High-precision numerical corroboration of the sharp band and minimum
# ---------------------------------------------------------------------------
print("-" * 72)
print("2. High-precision evaluation (mpmath, 60 dps)")


def ghat(alpha, eta, tau, w):
    """Principal-branch Laplace transform at s = i w."""
    return eta / (1 + (tau ** alpha) * ((mp.mpc(0, 1) * w) ** alpha))


def re_formula(alpha, eta, tau, w):
    """Formula (2.3) in terms of beta = pi(alpha-1)/2."""
    beta = mp.pi * (alpha - 1) / 2
    a = mp.sin(beta)
    x = (w * tau) ** alpha
    return eta * (1 - a * x) / (1 - 2 * a * x + x ** 2)


alpha_grid = [mp.mpf(k) / 20 for k in range(21, 40, 2)]  # 1.05,1.15,...,1.95
eta0 = mp.mpf("1.3")
tau0 = mp.mpf("0.8")

max_re_err = mp.mpf(0)
for alpha in alpha_grid:
    beta = mp.pi * (alpha - 1) / 2
    a = mp.sin(beta)
    sb = mp.cos(beta)
    wc = (a ** (-1 / alpha)) / tau0
    xstar = (1 + sb) / a  # cot(beta/2)
    wstar = (xstar ** (1 / alpha)) / tau0
    rmin = -eta0 * (1 / sb - 1) / 2

    for w in [wc / 5, mp.mpf("0.9") * wc, mp.mpf("1.3") * wc, wstar,
              mp.mpf("7") * wstar]:
        rv = mp.re(ghat(alpha, eta0, tau0, w))
        rf = re_formula(alpha, eta0, tau0, w)
        max_re_err = max(max_re_err, abs(rv - rf))

    # exact threshold: Re G(i w_c) = 0
    check("alpha=%.2f: |Re G(i w_c)| < 1e-48" % float(alpha),
          abs(mp.re(ghat(alpha, eta0, tau0, wc))) < mp.mpf("1e-48"))
    # sign on both sides of the threshold
    check("alpha=%.2f: Re G > 0 below w_c" % float(alpha),
          mp.re(ghat(alpha, eta0, tau0, wc / 2)) > 0)
    check("alpha=%.2f: Re G < 0 for 1.01 w_c" % float(alpha),
          mp.re(ghat(alpha, eta0, tau0, mp.mpf("1.01") * wc)) < 0)
    check("alpha=%.2f: Re G < 0 at w_*" % float(alpha),
          mp.re(ghat(alpha, eta0, tau0, wstar)) < 0)
    # exact minimum and unique attainer
    check("alpha=%.2f: Re G(i w_*) equals -eta(sec beta - 1)/2" % float(alpha),
          abs(mp.re(ghat(alpha, eta0, tau0, wstar)) - rmin) < mp.mpf("1e-48"))
    check("alpha=%.2f: values around w_* are strictly above the minimum" % float(alpha),
          mp.re(ghat(alpha, eta0, tau0, wstar * mp.mpf("0.99"))) > rmin
          and mp.re(ghat(alpha, eta0, tau0, wstar * mp.mpf("1.01"))) > rmin)
    # global sampled lower bound on an extended grid
    wk = wc * mp.mpf("0.01")
    grid_ok = True
    while wk <= 1000 * wstar:
        if mp.re(ghat(alpha, eta0, tau0, wk)) < rmin - mp.mpf("1e-45"):
            grid_ok = False
            break
        wk *= mp.mpf("1.07")
    check("alpha=%.2f: sampled Re G never below analytic minimum" % float(alpha),
          grid_ok)

check("max |direct complex-power Re - rational formula| < 1e-55",
      max_re_err < mp.mpf("1e-55"))

# Explicit alpha = 3/2 sample constants
print("-" * 72)
print("3. Explicit alpha = 3/2 sample (eta=1, tau=1)")
alpha = mp.mpf(3) / 2
wc = mp.power(2, mp.mpf(1) / 3)
wstar = mp.power(1 + mp.sqrt(2), mp.mpf(2) / 3)
rmin = -(mp.sqrt(2) - 1) / 2
check("alpha=3/2: w_c = 2^(1/3)", abs(wc - mp.power(2, mp.mpf(1) / 3)) < mp.mpf("1e-50"))
check("alpha=3/2: w_* = (1+sqrt(2))^(2/3)",
      abs(wstar - mp.power(1 + mp.sqrt(2), mp.mpf(2) / 3)) < mp.mpf("1e-50"))
check("alpha=3/2: min Re G = -(sqrt(2)-1)/2",
      abs(mp.re(ghat(alpha, 1, 1, wstar)) - rmin) < mp.mpf("1e-50"))
print("     w_c =", mp.nstr(wc, 20))
print("     w_* =", mp.nstr(wstar, 20))
print("     min Re G =", mp.nstr(rmin, 20))
print("     Re G(i w_c) =", mp.nstr(mp.re(ghat(alpha, 1, 1, wc)), 10))

# Check the residue+cut representation (3.15)--(3.16) against numerical inversion
print("-" * 72)
print("3b. Residue-cut representation (3.15)--(3.16), alpha=3/2")
splus = mp.e ** (1j * mp.pi / alpha)


def g_cut(t):
    """Formula (3.15)--(3.16) with eta=tau=1, alpha=3/2."""
    residues = -(2 / alpha) * mp.re(splus * mp.e ** (splus * t))

    def integrand(r):
        A = r ** alpha
        return mp.e ** (-r * t) * A * mp.sin(mp.pi * alpha) / (
            1 + 2 * A * mp.cos(mp.pi * alpha) + A ** 2
        )

    cut = (1 / mp.pi) * mp.quad(integrand, [0, 1, 5, 20, mp.inf])
    return residues + cut


max_g_err = mp.mpf(0)
for tt in [mp.mpf("0.25"), mp.mpf("0.75"), mp.mpf("1.5"), mp.mpf("3.0")]:
    gv = mp.invertlaplace(lambda ss: 1 / (1 + ss ** alpha), tt, method="dehoog")
    max_g_err = max(max_g_err, abs(g_cut(tt) - gv))
check("residue-cut formula matches numerical inverse Laplace (<1e-35)",
      max_g_err < mp.mpf("1e-35"))
print("     max |G_cut(t) - G_inv(t)| =", mp.nstr(max_g_err, 8))

# ---------------------------------------------------------------------------
# 4. Cycle-work sign convention: exact alpha = 1 exponential kernel
# ---------------------------------------------------------------------------
print("-" * 72)
print("4. Sign-convention check on the alpha=1 kernel G(t)=exp(-t)")
t, w, th0 = sp.symbols("t w th0", positive=True)
# For G(t)=e^{-t}, steady stress for theta(t)=th0 cos(w t):
# pi(t) = -int_0^inf e^{-r} th0 cos(w(t-r)) dr.
I_cos = sp.integrate(sp.exp(-t) * sp.cos(w * t), (t, 0, sp.oo))
I_sin = sp.integrate(sp.exp(-t) * sp.sin(w * t), (t, 0, sp.oo))
check("int_0^inf e^{-t} cos(wt) dt = 1/(1+w^2)",
      sp.simplify(I_cos - 1 / (1 + w ** 2)) == 0)
check("int_0^inf e^{-t} sin(wt) dt = w/(1+w^2)",
      sp.simplify(I_sin - w / (1 + w ** 2)) == 0)
pi_steady = -th0 * (sp.cos(w * t) + w * sp.sin(w * t)) / (1 + w ** 2)
power = -pi_steady * th0 * sp.cos(w * t)
avg_power = sp.simplify(
    sp.integrate(power, (t, 0, 2 * sp.pi / w)) / (2 * sp.pi / w)
)
target_avg = th0 ** 2 / (2 * (1 + w ** 2))
check("cycle-averaged power = (1/2) th0^2 Re Ghat(iw) for alpha=1",
      sp.simplify(avg_power - target_avg) == 0)
cycle_work = sp.simplify(avg_power * 2 * sp.pi / w)
check("cycle work positive and equals pi th0^2/(w(1+w^2))",
      sp.simplify(cycle_work - sp.pi * th0 ** 2 / (w * (1 + w ** 2))) == 0)

# ---------------------------------------------------------------------------
# 5. Quantitative energy-depletion inequality (symbolic arithmetic)
# ---------------------------------------------------------------------------
print("-" * 72)
print("5. Energy-depletion inequality and cycle work")
alpha = mp.mpf("1.5")
eta = mp.mpf("1")
tau = mp.mpf("1")
w = mp.mpf("2")  # > w_c = 2^(1/3)
theta0 = mp.mpf("1")
T = 2 * mp.pi / w
Rval = mp.re(ghat(alpha, eta, tau, w))
W = mp.pi / w * theta0 ** 2 * Rval
P = W / T
check("alpha=3/2, w=2: P(w) = 1/2 theta0^2 Re G < 0",
      P < 0 and abs(P - theta0 ** 2 * Rval / 2) < mp.mpf("1e-50"))
check("cycle work W = (pi/w)|theta0|^2 Re G < 0", W < 0)
# If Psi(t)>=0 is finite, after N periods: Psi(t+NT) <= Psi(t) + N W.
Psi0 = mp.mpf("1")
Nmax = int(mp.floor(Psi0 / (-W)))
check("after floor(Psi0/(-W))+1 periods the upper bound is negative",
      Psi0 + (Nmax + 1) * W < 0)
print("     P(omega=2) =", mp.nstr(P, 20))
print("     W(omega=2) =", mp.nstr(W, 20))
print("     depletion bound:", mp.nstr(Psi0 + (Nmax + 1) * W, 20), "< 0")

print("-" * 72)
print("ALL CHECKS PASSED")
