#!/usr/bin/env python3
"""
Deterministic verification script for `report.md`
("The Fujita critical exponent of the Bessel-tempered fractional heat
equation is 1+2/d").

All checks are CORROBORATIVE: the proof is in report.md, SSSS2-4.  Everything
here is deterministic: fixed finite grids, fixed mpmath precision, no
randomness.  Run:

    python3 verify.py

The script prints one line per check and ends with ALL CHECKS PASSED.
"""
import sys
import sympy as sp
import mpmath as mp

mp.mp.dps = 30

RESULTS = []


def check(name, cond, detail=""):
    ok = bool(cond)
    RESULTS.append((name, ok, detail))
    print(("PASS  " if ok else "FAIL  ") + name + ("   [" + detail + "]" if detail else ""))
    if not ok:
        raise AssertionError("check failed: " + name + " " + detail)


print("=" * 78)
print("verify.py -- deterministic checks for report.md (Fujita threshold 1+2/d)")
print("mpmath precision: %d decimal digits" % mp.mp.dps)
print("=" * 78)

# ---------------------------------------------------------------------------
# helpers
# ---------------------------------------------------------------------------
def c_s(s):
    return mp.mpf(2) ** s - 1


def A_const(d, s):
    return (4 * mp.pi * c_s(s)) ** (-d / 2)


def B_const(d, s):
    """(2 pi)^{-d} * int_{R^d} exp(-c_s |eta|^{2s}) deta, closed form."""
    return (mp.pi ** (d / 2) * mp.gamma(d / (2 * s))) / (
        (2 * mp.pi) ** d * s * mp.gamma(d / 2) * c_s(s) ** (d / (2 * s))
    )


def C_const(d, s):
    return A_const(d, s) + B_const(d, s)


def D_const(d, s):
    return 2 ** (d + 1) * (A_const(d, s) + 2 ** (d / (2 * s) - d / 2) * B_const(d, s))


def a0_const(d, s, p):
    th = d * (p - 1) / 2
    vals = [
        mp.mpf(1),
        ((th - 1) / 2) ** (1 / (p - 1)),
        (((d * p / 2 - 1) * 2 ** (-d / 2)) / 3) ** (1 / (p - 1)),
        (2 ** (1 - d * p / 2) / 3) ** (1 / (p - 1)),
        ((th - 1) * 2 ** (d / 2) * C_const(d, s) / D_const(d, s)) ** (1 / (p - 1)),
    ]
    return min(vals), vals


print()
print("-" * 78)
print("CHECK 1 -- Lemma 1: symbol lower bound with c_s = 2^s - 1 (sharp)")
print("-" * 78)

# 1a. symbolic identity at |xi| = lambda
s_sym, lam_sym = sp.symbols("s lam", positive=True)
lhs = (lam_sym ** 2 + lam_sym ** 2) ** s_sym - lam_sym ** (2 * s_sym)
rhs = (2 ** s_sym - 1) * lam_sym ** (2 * s_sym)
check("1a symbolic psi(lambda) = (2^s-1) lam^{2s}",
      sp.simplify(sp.powsimp(lhs - rhs, force=True)) == 0)

# 1b. numerical grid for the two case inequalities
s_list = [mp.mpf(1) / 10, mp.mpf(1) / 3, mp.mpf(1) / 2, mp.mpf(2) / 3, mp.mpf(9) / 10]
lam_list = [mp.mpf(1) / 4, mp.mpf(1), mp.mpf(3), mp.mpf(20)]
ys = []
for k in range(201):
    ys.append(mp.mpf(k) / 200)            # 0 .. 1
for k in range(1, 281):
    ys.append(1 + mp.mpf(k) / 40)         # 1.025 .. 8
viol = 0
worst_ratio = mp.inf
for s in s_list:
    cs = c_s(s)
    for lam in lam_list:
        for y in ys:
            xi = lam * y
            psi = (lam ** 2 + xi ** 2) ** s - lam ** (2 * s)
            if y <= 1:
                lb = cs * lam ** (2 * s - 2) * xi ** 2
            else:
                lb = cs * xi ** (2 * s)
            if y == 0:
                if psi != 0:
                    viol += 1
                continue
            ratio = psi / lb
            if ratio < worst_ratio:
                worst_ratio = ratio
            if psi < lb * (1 - mp.mpf("1e-24")):
                viol += 1
check("1b grid: psi >= c_s*(lam^{2s-2}xi^2 or xi^{2s}), 5x4x481 points",
      viol == 0, "min ratio psi/lb = %s" % mp.nstr(worst_ratio, 12))
check("1c sharpness: min ratio equals 1 (attained at y=1)", abs(worst_ratio - 1) < mp.mpf("1e-20"))

# 1d. F(w) = (1+w)^s - w^s is strictly decreasing on (0,1]
mono = True
for s in s_list:
    prev = None
    for k in range(1, 201):
        w = mp.mpf(k) / 200
        Fv = (1 + w) ** s - w ** s
        if prev is not None and Fv >= prev:
            mono = False
        prev = Fv
check("1d F(w)=(1+w)^s-w^s strictly decreasing on (0,1]", mono)

# 1e. chord inequality h(z)=(1+z)^s-1 >= (2^s-1) z on [0,1]
chord = True
for s in s_list:
    for k in range(0, 201):
        z = mp.mpf(k) / 200
        if (1 + z) ** s - 1 < (2 ** s - 1) * z - mp.mpf("1e-25"):
            chord = False
check("1e chord: (1+z)^s-1 >= (2^s-1) z on [0,1] for all tested s", chord)


print()
print("-" * 78)
print("CHECK 2 -- Lemma 2: kernel L^infinity bound, exponents, scaling")
print("-" * 78)

# exact closed forms of Part VI (Theorem 6.1 and Corollary 4.4(2)):
#   d=1, s=1/2, lambda=1 :  p_{1,t}(x) = e^t t/(pi sqrt(x^2+t^2)) K_1(sqrt(x^2+t^2))
#   d=1, s=1/2, lambda>0 :  p_{lam,t}(x) = e^{t lam} lam t/(pi sqrt(x^2+t^2)) K_1(lam sqrt(x^2+t^2))
#   d=1, s=1/2, lambda=0 :  p_{0,t}(x) = t/(pi (x^2+t^2))
def p1(t, x):
    r = mp.sqrt(x * x + t * t)
    return mp.e ** t * t / (mp.pi * r) * mp.besselk(1, r)


def plam(lam, t, x):
    r = mp.sqrt(x * x + t * t)
    return mp.e ** (t * lam) * lam * t / (mp.pi * r) * mp.besselk(1, lam * r)


def p0(t, x):
    return t / (mp.pi * (x * x + t * t))


# 2a. normalisation and positivity
for t in [mp.mpf("0.3"), mp.mpf(1), mp.mpf(7)]:
    mass = mp.quad(lambda x: p1(t, x), [-mp.inf, -5, 0, 5, mp.inf])
    check("2a d=1,s=1/2: int p_{1,t} = 1 at t=%s" % t, abs(mass - 1) < mp.mpf("1e-18"),
          "mass=%s" % mp.nstr(mass, 15))
pos = all(p1(mp.mpf(2), mp.mpf(x)) > 0 for x in [-10, -1, 0, mp.mpf("0.7"), 3])
check("2b p_{1,t} > 0 on grid", pos)

# 2c. bound (2.2):  sup_x p_{1,t}(x) <= A t^{-1/2} + B t^{-1}
A1 = A_const(1, mp.mpf(1) / 2)
B1 = B_const(1, mp.mpf(1) / 2)
C1 = C_const(1, mp.mpf(1) / 2)
tgrid = [mp.mpf("0.01"), mp.mpf("0.1"), mp.mpf("0.5"), mp.mpf(1), mp.mpf(3),
         mp.mpf(10), mp.mpf(50)]
xgrid = [mp.mpf(k) / 4 for k in range(0, 61)]
worst = mp.mpf(0)
for t in tgrid:
    sup_num = max(p1(t, x) for x in xgrid)
    bound = A1 * t ** (-mp.mpf(1) / 2) + B1 * t ** (-1)
    worst = max(worst, sup_num / bound)
    if sup_num > bound:
        raise AssertionError("kernel bound failed at t=%s" % t)
check("2c sup_x p_{1,t} <= A t^{-1/2} + B t^{-1} on t-grid", True,
      "max ratio = %s ; A=%s B=%s" % (mp.nstr(worst, 8), mp.nstr(A1, 8), mp.nstr(B1, 8)))

# 2d. t >= 1: sup <= C t^{-1/2}
worst2 = mp.mpf(0)
for t in [mp.mpf(1), mp.mpf(3), mp.mpf(10), mp.mpf(50), mp.mpf(200)]:
    sup_num = max(p1(t, x) for x in xgrid)
    worst2 = max(worst2, sup_num / (C1 * t ** (-mp.mpf(1) / 2)))
check("2d t>=1: sup_x p_{1,t} <= C t^{-1/2} (C=C_{1,s})", worst2 <= 1,
      "max ratio = %s" % mp.nstr(worst2, 8))

# 2e. decay exponents by log-log slope of sup_x p = p(0)
def slope(f, t1, t2):
    return (mp.log(f(t2, 0)) - mp.log(f(t1, 0))) / (mp.log(t2) - mp.log(t1))

sl_tem = slope(p1, mp.mpf(2000), mp.mpf(20000))
check("2e tempered: log-log slope of sup p_{1,t} -> -d/2 = -1/2",
      abs(sl_tem + mp.mpf("0.5")) < mp.mpf("0.01"), "slope=%s" % mp.nstr(sl_tem, 10))
sl_unt = slope(p0, mp.mpf(2000), mp.mpf(20000))
check("2f untempered: log-log slope of sup p_{0,t} -> -d/(2s) = -1",
      abs(sl_unt + 1) < mp.mpf("1e-6"), "slope=%s" % mp.nstr(sl_unt, 10))

# 2g. scaling (F3) p_{lam,t}(x) = lam^d p_{1, lam^{2s} t}(lam x), s=1/2, d=1
scale_err = mp.mpf(0)
for lam in [mp.mpf("0.3"), mp.mpf("2.5"), mp.mpf(7)]:
    for t in [mp.mpf("0.4"), mp.mpf(2)]:
        for x in [mp.mpf("0.2"), mp.mpf("1.1"), mp.mpf(3)]:
            a = plam(lam, t, x)
            b = lam * p1(lam ** (2 * mp.mpf(1) / 2) * t, lam * x)
            scale_err = max(scale_err, abs(a - b) / abs(a))
check("2g archived scaling p_{lam,t}(x) = lam^d p_{1,lam^{2s}t}(lam x)",
      scale_err < mp.mpf("1e-20"), "max rel err = %s" % mp.nstr(scale_err, 6))

# 2h. symbol scaling identity psi_{1,s}(xi/lam) = lam^{-2s} psi_{lam,s}(xi)
sym_err = mp.mpf(0)
for s in [mp.mpf("0.3"), mp.mpf("0.5"), mp.mpf("0.8")]:
    for lam in [mp.mpf("0.5"), mp.mpf(2), mp.mpf(9)]:
        for xi in [mp.mpf("0.1"), mp.mpf("1"), mp.mpf(4)]:
            l = (1 + (xi / lam) ** 2) ** s - 1
            r = lam ** (-2 * s) * ((lam ** 2 + xi ** 2) ** s - lam ** (2 * s))
            sym_err = max(sym_err, abs(l - r))
check("2h symbol scaling psi_{1,s}(xi/lam)=lam^{-2s}psi_{lam,s}(xi)", sym_err < mp.mpf("1e-25"))


print()
print("-" * 78)
print("CHECK 3 -- archived tilt (2.4) and moments (5.2): s=1/2 explicit q_t")
print("-" * 78)

s = mp.mpf(1) / 2
lam = mp.mpf("1.3")
t = mp.mpf("0.7")


def q(t, u):
    return t / (2 * mp.sqrt(mp.pi)) * u ** (-mp.mpf("1.5")) * mp.e ** (-t * t / (4 * u))


def mu(u):
    return mp.e ** (t * lam ** (2 * s) - lam ** 2 * u) * q(t, u)


pts = [0, mp.mpf("0.05"), mp.mpf("0.3"), 2, 10, 100, mp.inf]
Z = mp.quad(mu, pts)
check("3a int mu_{lam,t} = 1", abs(Z - 1) < mp.mpf("1e-18"), "Z=%s" % mp.nstr(Z, 15))
m1 = mp.quad(lambda u: u * mu(u), pts)
m2 = mp.quad(lambda u: u ** 2 * mu(u), pts)
var = m2 - m1 ** 2
check("3b E[S_t] = s lam^{2s-2} t", abs(m1 - s * lam ** (2 * s - 2) * t) < mp.mpf("1e-18"),
      "num=%s" % mp.nstr(m1, 14))
check("3c Var(S_t) = s(1-s) lam^{2s-4} t",
      abs(var - s * (1 - s) * lam ** (2 * s - 4) * t) < mp.mpf("1e-18"))
# archived second moment (5.2) of the kernel: int |x|^2 p_{lam,t} = 2 d s t lam^{2s-2}
# and by subordination E|B_{S_t}|^2 = 2d E[S_t]; consistency:
d = 1
lhs5 = 2 * d * m1
rhs5 = 2 * d * s * t * lam ** (2 * s - 2)
check("3d consistency with archived moment (5.2): 2d E[S_t] = 2dst lam^{2s-2}",
      abs(lhs5 - rhs5) < mp.mpf("1e-25"))


print()
print("-" * 78)
print("CHECK 4 -- Theorem A: blow-up chain, monotonicity, time bound T_*")
print("-" * 78)

# 4a. symbolic exponent identities
d_s, p_s, T_s, K_s, G_s = sp.symbols("d p T K G", positive=True)
theta = d_s * (p_s - 1) / 2
check("4a (1-p)(-d/2) = theta", sp.simplify((1 - p_s) * (-d_s / 2) - theta) == 0)
# G0^{1-p} with G0 = K (T+1)^{-d/2}
expr = (K_s * (T_s + 1) ** (-d_s / 2)) ** (1 - p_s) - K_s ** (1 - p_s) * (T_s + 1) ** theta
check("4b G0<=K(T+1)^{-d/2} implies G0^{1-p}<=K^{1-p}(T+1)^theta",
      sp.simplify(sp.powsimp(expr, force=True)) == 0)
# derivative of f(T) = (p-1) T (T+1)^{-theta}
fT = (p_s - 1) * T_s * (T_s + 1) ** (-theta)
dfT = sp.diff(fT, T_s)
target = (p_s - 1) * (T_s + 1) ** (-theta - 1) * (1 + (1 - theta) * T_s)
check("4c f'(T) = (p-1)(T+1)^{-theta-1}(1+(1-theta)T)",
      sp.simplify(sp.powsimp(sp.expand(dfT - target), force=True)) == 0)
# (1-pop) * (-d/2) = theta means (T+1)^theta = (T+1)^{d(p-1)/2}; also check
# 1 - d p/2 <= -d/2  <=>  theta >= 1
check("4d 1-dp/2 = -d/2 - (theta-1)",
      sp.simplify((1 - d_s * p_s / 2) - (-d_s / 2 - (theta - 1))) == 0)

# 4e. numerical validity of T_* for a list of (d,p,M) (lambda=1, s=1/2)
print("    (lambda=1, s=1/2; M = ||u_0||_1)")
valid = True
for (dd, pp, MM) in [(1, "1.5", "0.1"), (1, "2", "0.05"), (1, "2.5", "1.0"),
                     (2, "1.5", "0.3"), (2, "2", "0.1"), (3, "1.2", "0.2"),
                     (1, "2.9", "0.01"), (5, "1.1", "0.05")]:
    dd = mp.mpf(dd); pp = mp.mpf(pp); MM = mp.mpf(MM)
    th = dd * (pp - 1) / 2
    if not (0 < th < 1):
        continue
    C = C_const(dd, mp.mpf(1) / 2)
    K = C * MM
    Tstar = max(mp.mpf(1), (2 ** th * K ** (1 - pp) / (pp - 1)) ** (1 / (1 - th)))
    fTstar = (pp - 1) * Tstar * (Tstar + 1) ** (-th)
    ok = fTstar > K ** (1 - pp)
    valid = valid and ok
    # scalar comparison ODE w' = w^p, w(0) = G0 <= K (T*+1)^{-d/2}:
    G0 = K * (Tstar + 1) ** (-dd / 2)
    t_blow = (pp - 1) ** (-1) * G0 ** (1 - pp)
    valid = valid and (t_blow <= Tstar + mp.mpf("1e-20"))
    print("    d=%s p=%s M=%s : theta=%s T_*=%s  f(T_*)/K^{1-p}=%s  t_blow=%s"
          % (dd, pp, mp.nstr(MM, 3), mp.nstr(th, 5), mp.nstr(Tstar, 8),
             mp.nstr(fTstar / K ** (1 - pp), 6), mp.nstr(t_blow, 8)))
check("4e T_* is a valid upper bound on the existence time (grid of 8 cases)", valid)

# 4f. monotonicity of f and blow-up of T_* as p -> endpoints
th0 = mp.mpf("0.75")
Ts = [mp.mpf(k) / 10 for k in range(1, 200)]
fs = [(1 - 1) + (mp.mpf("0.75")) * T * (T + 1) ** (-mp.mpf("0.75")) for T in Ts]
check("4f f(T) increasing on the grid (theta=0.75)", all(fs[i] < fs[i + 1] for i in range(len(fs) - 1)))

# 4g. endpoint p = 1+2/d: theta = 1, left side of (0.3) tends to p-1
dd = mp.mpf(1); pp = mp.mpf(3)  # d=1, p_c=3, theta=1
thc = dd * (pp - 1) / 2
check("4g theta(p_c)=1 for d=1,p=3", abs(thc - 1) < mp.mpf("1e-25"))
Mbig = mp.mpf("500"); C = C_const(dd, mp.mpf(1) / 2); K = C * Mbig
# K^{1-p} < p-1  =>  contradiction for large T
ok_end = (K ** (1 - pp) < pp - 1)
check("4h endpoint: large datum satisfies K^{1-p} < p-1 (conditional blow-up)",
      ok_end, "K=%s  K^{1-p}=%s  p-1=%s" % (mp.nstr(K, 6), mp.nstr(K ** (1 - pp), 6), mp.nstr(pp - 1, 4)))
Msmall = mp.mpf("0.01"); Ks = C * Msmall
check("4i endpoint: small datum does NOT satisfy the criterion (left open)",
      not (Ks ** (1 - pp) < pp - 1))


print()
print("-" * 78)
print("CHECK 5 -- Theorem B: explicit constants, conditions, bounds")
print("-" * 78)

cases = [
    (1, mp.mpf(1) / 2, 4),
    (1, mp.mpf(1) / 2, 10),
    (2, mp.mpf(1) / 2, mp.mpf("2.5")),
    (2, mp.mpf(1) / 2, 5),
    (3, mp.mpf(7) / 10, 2),
    (3, mp.mpf(7) / 10, 4),
    (1, mp.mpf(3) / 10, mp.mpf("3.2")),
    (5, mp.mpf(1) / 2, 3),
]
allok = True
for (dd, ss, pp) in cases:
    dd = mp.mpf(dd); pp = mp.mpf(pp)
    th = dd * (pp - 1) / 2
    assert th > 1
    c = c_s(ss); A = A_const(dd, ss); B = B_const(dd, ss); C = A + B
    D = D_const(dd, ss)
    a0, vals = a0_const(dd, ss, pp)
    a = a0
    c1 = 2 * a ** (pp - 1) / (th - 1) <= 1
    c2 = a ** (pp - 1) <= (dd * pp / 2 - 1) * 2 ** (-dd / 2) / 3 * (1 + mp.mpf("1e-25"))
    c3 = a ** (pp - 1) <= 2 ** (1 - dd * pp / 2) / 3 * (1 + mp.mpf("1e-25"))
    c4 = a ** (pp - 1) <= (th - 1) * 2 ** (dd / 2) * C / D * (1 + mp.mpf("1e-25"))
    ok = c1 and c2 and c3 and c4 and a0 > 0
    allok = allok and ok
    print("    d=%-2s s=%-5s p=%-4s theta=%-8s c_s=%-9s A=%-9s B=%-9s a0=%-9s cond=(%s,%s,%s,%s)"
          % (dd, mp.nstr(ss, 3), mp.nstr(pp, 4), mp.nstr(th, 6), mp.nstr(c, 6),
             mp.nstr(A, 6), mp.nstr(B, 6), mp.nstr(a0, 6), c1, c2, c3, c4))
check("5a all four conditions (0.8) hold at a = a0; a0 > 0 for the table", allok)

# 5b. derived bounds with a = a0, N = 0 and M = a0 / (3 2^{d/2} C)
allok = True
for (dd, ss, pp) in cases:
    dd = mp.mpf(dd); pp = mp.mpf(pp)
    th = dd * (pp - 1) / 2
    A = A_const(dd, ss); B = B_const(dd, ss); C = A + B; D = D_const(dd, ss)
    a0, _ = a0_const(dd, ss, pp)
    a = a0
    M = a / (3 * 2 ** (dd / 2) * C)
    N = mp.mpf(0)
    # L^1 bound
    ok1 = M + 2 * M * a ** (pp - 1) / (th - 1) <= 2 * M
    ok1 = ok1 and 2 ** (dd / 2) * (N + C * M) <= a / 3 * (1 + mp.mpf("1e-25"))
    # I_2 bound
    ok2 = 2 ** (dd / 2 + th - 1) * a ** pp <= a / 3 * (1 + mp.mpf("1e-25"))
    # I_1, t <= 1
    ok3 = a ** pp / (dd * pp / 2 - 1) <= (a / 3) * 2 ** (-dd / 2) * (1 + mp.mpf("1e-25"))
    # I_1, t >= 1
    ok4 = D * M * a ** (pp - 1) / (th - 1) <= a / 3 * (1 + mp.mpf("1e-25"))
    # integrals over t
    tt = [mp.mpf(k) / 10 for k in range(0, 51)] + [mp.mpf(k) for k in range(6, 40)]
    for t in tt:
        # (4.3a) bound, used only for t<=1, with (1+t)^{-d/2} >= 2^{-d/2}
        if t <= 1:
            ok = (a ** pp / (dd * pp / 2 - 1)) <= (a / 3) * (1 + t) ** (-dd / 2) * (1 + mp.mpf("1e-25"))
            ok3 = ok3 and ok
        else:
            lhs = 2 ** (dd / 2) * (A * 2 ** (dd / 2) + B * 2 ** (dd / (2 * ss))) * 2 * M * a ** (pp - 1) / (th - 1) * (1 + t) ** (-dd / 2)
            ok = lhs <= (a / 3) * (1 + t) ** (-dd / 2) * (1 + mp.mpf("1e-25"))
            ok4 = ok4 and ok
    # integral identities used in (a):
    #   int_0^inf (1+s)^{-th} ds = 1/(th-1)   and   J(t) := int_0^{t/2}(1+s)^{-th} ds
    # With w = 1/(1+s) the first becomes int_0^1 w^{th-2} dw; with the further
    # substitution w = u^{1/(th-1)} the integrand is the constant 1/(th-1).
    aa = 1 / (th - 1)
    sub_err = max(abs((u ** aa) ** (th - 2) * aa * u ** (aa - 1) - aa)
                  for u in [mp.mpf(k) / 20 for k in range(1, 20)])
    Jmax = (1 - (1 + mp.mpf("0.5") * 0) ** (1 - th)) / (th - 1)  # =0
    # closed-form antiderivative, checked against a fine Riemann sum away from 0
    ok5 = sub_err < mp.mpf("1e-22")
    for tq in [mp.mpf("0.4"), mp.mpf(1), mp.mpf(5)]:
        J_closed = (1 - (1 + tq / 2) ** (1 - th)) / (th - 1)
        # composite trapezoid on [0, tq/2] as an independent numerical check
        Nn = 4000
        h = (tq / 2) / Nn
        acc = 0
        for j in range(Nn + 1):
            xj = j * h
            wt = 0.5 if (j == 0 or j == Nn) else 1.0
            acc += wt * (1 + xj) ** (-th)
        J_trap = acc * h
        ok5 = ok5 and abs(J_trap - J_closed) < mp.mpf("1e-6") and J_closed <= 1 / (th - 1) + mp.mpf("1e-25")
    allok = allok and ok1 and ok2 and ok3 and ok4 and ok5
check("5b derived bounds (4.1),(4.2),(4.3a),(4.3b) hold with a=a0 on t-grid", allok)


print()
print("-" * 78)
print("CHECK 6 -- threshold arithmetic and consistency at s=1")
print("-" * 78)

# 6a. 1+2s/d < 1+2/d for 0<s<1
inc = all(1 + 2 * s / d < 1 + 2 / d + mp.mpf("1e-25")
          for d in [1, 2, 3, 10] for s in [mp.mpf("0.05"), mp.mpf("0.5"), mp.mpf("0.99")])
check("6a 1+2s/d < 1+2/d for 0<s<1 (grid)", inc)

# 6b. d=1,s=1/2: untempered exponent 2, tempered exponent 3; p=2.5 lies between
d = mp.mpf(1); s = mp.mpf(1) / 2
pc_unt = 1 + 2 * s / d
pc_tem = 1 + 2 / d
p = mp.mpf("2.5")
check("6b d=1,s=1/2: p_c(0)=2, p_c(lam)=3, and p=2.5 is strictly between",
      abs(pc_unt - 2) < mp.mpf("1e-25") and abs(pc_tem - 3) < mp.mpf("1e-25") and pc_unt < p < pc_tem)
th = d * (p - 1) / 2
th0 = d * (p - 1) / (2 * s)
check("6c p=2.5: tempered theta=3/4<1 (blow-up) and untempered theta_0=3/2>1 (existence)",
      abs(th - mp.mpf("0.75")) < mp.mpf("1e-25") and abs(th0 - mp.mpf("1.5")) < mp.mpf("1e-25"))

# 6d. consistency at s=1: symbol = |xi|^2, c_1 = 1, A_{d,1} = (4 pi)^{-d/2}
err = mp.mpf(0)
for lam in [mp.mpf("0.4"), mp.mpf(1), mp.mpf(5)]:
    for xi in [mp.mpf("0.1"), mp.mpf("1"), mp.mpf(6)]:
        err = max(err, abs(((lam ** 2 + xi ** 2) ** 1 - lam ** 2) - xi ** 2))
check("6d s=1: psi_{lam,1}(xi) = |xi|^2", err < mp.mpf("1e-25"))
check("6e s=1: c_1 = 1 and A_{d,1} = (4 pi)^{-d/2}",
      abs(c_s(mp.mpf(1)) - 1) < mp.mpf("1e-25")
      and all(abs(A_const(dd, mp.mpf(1)) - (4 * mp.pi) ** (-mp.mpf(dd) / 2)) < mp.mpf("1e-25")
              for dd in [1, 2, 3]))
check("6f s->1: 1+2s/d -> 1+2/d",
      all(abs((1 + 2 * mp.mpf("0.999999") / dd) - (1 + 2 / dd)) < mp.mpf("1e-5") for dd in [1, 3]))

# 6g. verify the closed-form normalisation constant B_{d,s} = (2pi)^{-d} int e^{-c_s|eta|^{2s}}
#     numerically in d=1 for s=1/2 and s=1/3
# 6g. check the closed form B_{1,s} = (1/(2 pi s)) c_s^{-1/(2s)} Gamma(1/(2s))
#     against direct quadrature after the substitution z = c_s r^{2s}
for ss in [mp.mpf(1) / 2, mp.mpf(1) / 3]:
    c = c_s(ss)
    num = (1 / (2 * mp.pi * ss)) * c ** (-1 / (2 * ss)) * mp.quad(
        lambda z: mp.e ** (-z) * z ** (1 / (2 * ss) - 1), [0, 1, 10, mp.inf])
    exact = B_const(1, ss)
    check("6g B_{1,s} closed form matches quadrature at s=%s" % mp.nstr(ss, 3),
          abs(num - exact) / exact < mp.mpf("1e-20"),
          "num=%s exact=%s" % (mp.nstr(num, 12), mp.nstr(exact, 12)))


print()
print("=" * 78)
n = len(RESULTS)
nfail = sum(1 for _, ok, _ in RESULTS if not ok)
print("total checks: %d   passed: %d   failed: %d" % (n, n - nfail, nfail))
assert nfail == 0
print("ALL CHECKS PASSED")
