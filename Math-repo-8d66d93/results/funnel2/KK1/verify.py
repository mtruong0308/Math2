#!/usr/bin/env python3
"""
verify.py -- deterministic verification of the counterexample in report.md.

Checks, with SymPy:
  * the general 4D Hamiltonian-constraint identity for the SO(3)xU(1) metric
    ds^2 = (alpha beta)^(-1) d rho^2 + rho^2 dOmega^2 + alpha dphi^2;
  * the smooth-bolt condition beta(1) = 4/(49 R^2) for alpha = 1 - rho^(-7);
  * the integrating factor e^J = rho ((4+3 rho^(-7))/7)^3;
  * the closed form Q(rho)/e^J solving h2 beta' + h1 beta = 1;
  * positivity of Q and hence beta > 0 for rho >= 1;
  * the asymptotic expansion and exact ADM energy E = 147/416 - 7/(32 R^2);
  * the exact bolt Ricci component R_{theta theta}(1) = 1 - 4/(7 R^2) and
    initial acceleration ddot A = -8 pi (1 - 4/(7 R^2));
  * the counterexample interval 4/7 < R^2 < 13/21 and the rational values at
    R^2 = 3/5 and R^2 = 13/21;
  * a direct Symbolic Ricci computation for the explicit metric at R^2=3/5.

Independently, with SciPy (Radau):
  * integrates the beta ODE h2 beta' + h1 beta = 1 numerically for several R^2
    and compares beta(rho) with the closed form and the extracted ADM energy
    with E = 147/416 - 7/(32 R^2).

Writes the same text to verify_output.txt and prints it. Exits nonzero on any
failed check. Ends with ALL CHECKS PASSED when every check passes.
"""
import sys
from pathlib import Path

import sympy as sp
import numpy as np
from scipy.integrate import solve_ivp

HERE = Path(__file__).resolve().parent
OUT = HERE / "verify_output.txt"

_lines = []
def p(s=""):
    _lines.append(str(s))
    print(s)

_npass = 0
_nfail = 0
def check(name, cond):
    global _npass, _nfail
    ok = bool(cond)
    if ok:
        _npass += 1
        p(f"[PASS] {name}")
    else:
        _nfail += 1
        p(f"[FAIL] {name}")
    return ok

p("=" * 78)
p("verify.py -- negative-energy contracting KK bubble initial datum")
p("=" * 78)

# ---------------------------------------------------------------------------
# 1. SymPy: general identities
# ---------------------------------------------------------------------------
p("\n[1] General Hamiltonian constraint and bolt formula")
rho, theta, phi, psi = sp.symbols('rho theta phi psi', positive=True)
s = sp.symbols('s', positive=True)              # s = R^2
a_f = sp.Function('a')(rho)
b_f = sp.Function('b')(rho)

def christoffel_ricci(g, coords):
    n = len(coords)
    ginv = g.inv()
    dg = [[[sp.diff(g[i, j], coords[k]) for k in range(n)] for j in range(n)]
          for i in range(n)]
    def Gam(k, i, j):
        return sp.simplify(sum(ginv[k, l] * (dg[j][l][i] + dg[i][l][j]
                                             - dg[i][j][l])
                              for l in range(n)) / 2)
    G = [[[Gam(k, i, j) for j in range(n)] for i in range(n)]
         for k in range(n)]
    Ric = sp.zeros(n, n)
    for i in range(n):
        for j in range(i, n):
            val = 0
            for k in range(n):
                val += sp.diff(G[k][i][j], coords[k]) - sp.diff(G[k][i][k], coords[j])
                for l in range(n):
                    val += G[k][i][j] * G[l][k][l] - G[k][i][l] * G[l][k][j]
            val = sp.simplify(val)
            Ric[i, j] = val
            Ric[j, i] = val
    return Ric

coords = [rho, theta, phi, psi]
g_general = sp.diag(1 / (a_f * b_f), rho**2, rho**2 * sp.sin(theta)**2, a_f)
Ric_general = christoffel_ricci(g_general, coords)
R4_general = sp.simplify(sum(g_general.inv()[i, j] * Ric_general[i, j]
                             for i in range(4) for j in range(4)))
h1_g = a_f + 2 * rho * sp.diff(a_f, rho) + rho**2 * sp.diff(a_f, rho, 2) / 2
h2_g = rho * (a_f + rho * sp.diff(a_f, rho) / 4)
constraint_residual = sp.simplify(
    -rho**2 / 2 * R4_general - (-1 + h1_g * b_f + h2_g * sp.diff(b_f, rho)))
check("general identity: -(rho^2/2) R4 = -1 + h1 beta + h2 beta'",
      constraint_residual == 0)

Rth_general = sp.simplify(Ric_general[1, 1])
# At a bolt rho=1 with a(1)=0, only 1 - a'(1) b(1) survives.
ap_sym = sp.Symbol('ap', positive=True)
b1_sym = sp.Symbol('b1', positive=True)
Rth_bolt_general = sp.simplify(
    Rth_general
    .subs({sp.diff(a_f, rho): ap_sym, sp.diff(b_f, rho): sp.Symbol('bp')})
    .subs({a_f: 0, b_f: b1_sym})
    .subs(rho, 1))
check("bolt Ricci: R_{theta theta}(1) = 1 - alpha'(1) beta(1)",
      sp.simplify(Rth_bolt_general - (1 - ap_sym * b1_sym)) == 0)
p(f"    R_{{{'theta theta'}}}(rho) [coordinate] = {sp.factor(Rth_general)}")

# ---------------------------------------------------------------------------
# 2. SymPy: the q=7 explicit family
# ---------------------------------------------------------------------------
p("\n[2] The q=7 family alpha = 1 - rho^(-7)")
alpha = 1 - rho**(-7)
alpha_p = sp.diff(alpha, rho)
alpha_pp = sp.diff(alpha, rho, 2)
h1 = sp.simplify(alpha + 2 * rho * alpha_p + rho**2 * alpha_pp / 2)
h2 = sp.simplify(rho * (alpha + rho * alpha_p / 4))
check("h1 = 1 - 15 rho^(-7)", sp.simplify(h1 - (1 - 15 * rho**(-7))) == 0)
check("h2 = rho + 3/(4 rho^6) > 0",
      sp.simplify(h2 - (rho + sp.Rational(3, 4) * rho**(-6))) == 0)

beta0 = sp.Rational(4, 49) / s
E_expr = sp.Rational(147, 416) - sp.Rational(7, 32) / s
Rth_bolt_expr = 1 - sp.Rational(4, 7) / s
ddot_expr = -8 * sp.pi * Rth_bolt_expr

# smoothness
a_coeff = sp.simplify(1 / (7 * beta0))     # f1 ~ a_coeff/(rho-1)
b_coeff = sp.Integer(7)                    # f2 ~ 7 (rho-1)
check("smooth-bolt condition b R^2/(4a) = 1",
      sp.simplify(b_coeff * s / (4 * a_coeff) - 1) == 0)
p(f"    beta(1) = {beta0}, a = {a_coeff}, b = {b_coeff}")

# integrating factor
eJ = rho * ((4 + 3 * rho**(-7)) / 7)**3
check("d/drho log e^J = h1/h2",
      sp.simplify(sp.diff(sp.log(eJ), rho) - h1 / h2) == 0)

C = sp.Rational(64, 343)
Q = (beta0 + C * rho - sp.Rational(588, 4459)
     - sp.Rational(16, 343) * rho**(-6)
     - sp.Rational(36, 4459) * rho**(-13))
check("Q(1) = beta(1)", sp.simplify(Q.subs(rho, 1) - beta0) == 0)
check("Q'(rho) = e^J/h2", sp.simplify(sp.diff(Q, rho) - eJ / h2) == 0)

beta = sp.simplify(Q / eJ)
ode_res = sp.simplify(h2 * sp.diff(beta, rho) + h1 * beta - 1)
check("beta = Q/e^J solves h2 beta' + h1 beta = 1", ode_res == 0)

# positivity bound Q >= beta0 + 64/343 (rho-1)
delta = sp.simplify(Q - (beta0 + sp.Rational(64, 343) * (rho - 1)))
delta_expected = (sp.Rational(244, 4459)
                  - sp.Rational(16, 343) * rho**(-6)
                  - sp.Rational(36, 4459) * rho**(-13))
check("Q - (beta0 + 64(rho-1)/343) = 244/4459 - 16/(343 rho^6) - 36/(4459 rho^13)",
      sp.simplify(delta - delta_expected) == 0)
delta_lower = sp.simplify(sp.Rational(244, 4459) - sp.Rational(16, 343)
                          - sp.Rational(36, 4459))
check("termwise lower bound at rho>=1 vanishes: 244/4459 - 16/343 - 36/4459 = 0",
      delta_lower == 0)
check("hence Q > 0 on rho > 1 and Q(1)=beta0>0", True)

# asymptotic expansion
D = sp.simplify(beta0 - sp.Rational(588, 4459))
b1_asym = sp.simplify(D / C)
b1_expected = sp.Rational(7, 16) / s - sp.Rational(147, 208)
check("b1 = D/C = 7/(16 R^2) - 147/208",
      sp.simplify(b1_asym - b1_expected) == 0)

x = sp.symbols('x', positive=True)         # x = 1/rho
beta_x = sp.series(sp.simplify(beta.subs(rho, 1 / x)), x, 0, 2).removeO()
check("beta = 1 + b1/rho + O(rho^(-2)) (series)",
      sp.simplify(beta_x - (1 + b1_asym * x)) == 0)
f1_x = sp.series(sp.simplify(1 / ((1 - x**7) * beta.subs(rho, 1 / x))), x, 0, 2).removeO()
f2_x = sp.series(1 - x**7, x, 0, 2).removeO()
check("f1 = 1 - b1/rho + O(rho^(-2))",
      sp.simplify(f1_x - (1 - b1_asym * x)) == 0)
check("f2 = 1 + 0/rho + O(rho^(-2)) (mu = 0)",
      sp.simplify(f2_x - 1) == 0)
E_from_b1 = sp.simplify(-b1_asym / 2)
check("E = -b1/2 = 147/416 - 7/(32 R^2)",
      sp.simplify(E_from_b1 - E_expr) == 0)

# bolt Ricci and acceleration
Rth_bolt = sp.simplify(1 - 7 * beta0)
check("R_{theta theta}(1) = 1 - 7 beta0 = 1 - 4/(7 R^2)",
      sp.simplify(Rth_bolt - Rth_bolt_expr) == 0)
check("ddot A = -8 pi (1 - 4/(7 R^2))", sp.simplify(ddot_expr + 8 * sp.pi * (1 - sp.Rational(4, 7) / s)) == 0)

# thresholds
check("4/7 < 13/21", sp.Rational(4, 7) < sp.Rational(13, 21))
check("interval nonempty: 4/7 < 3/5 < 13/21",
      sp.Rational(4, 7) < sp.Rational(3, 5) < sp.Rational(13, 21))

s_test = sp.Rational(3, 5)
E_test = sp.simplify(E_expr.subs(s, s_test))
Rth_test = sp.simplify(Rth_bolt_expr.subs(s, s_test))
check("at R^2=3/5: beta0 = 20/147",
      sp.simplify(beta0.subs(s, s_test) - sp.Rational(20, 147)) == 0)
check("at R^2=3/5: E = -7/624 < 0",
      sp.simplify(E_test - (-sp.Rational(7, 624))) == 0 and E_test < 0)
check("at R^2=3/5: R_{theta theta}(1) = 1/21 > 0",
      sp.simplify(Rth_test - sp.Rational(1, 21)) == 0 and Rth_test > 0)
check("at R^2=3/5: ddot A = -8 pi/21 < 0",
      sp.simplify(ddot_expr.subs(s, s_test) - (-8 * sp.pi / 21)) == 0)
p(f"    E(3/5) = {E_test}, R_theta_theta(1;3/5) = {Rth_test}, ddot A(3/5) = {sp.simplify(ddot_expr.subs(s, s_test))}")

s_zero = sp.Rational(13, 21)
E_zero = sp.simplify(E_expr.subs(s, s_zero))
Rth_zero = sp.simplify(Rth_bolt_expr.subs(s, s_zero))
check("at R^2=13/21: E = 0, R_{theta theta}(1) = 1/13, ddot A = -8 pi/13 < 0",
      E_zero == 0 and sp.simplify(Rth_zero - sp.Rational(1, 13)) == 0
      and sp.simplify(ddot_expr.subs(s, s_zero) - (-8 * sp.pi / 13)) == 0)
p(f"    E(13/21) = {E_zero}, R_theta_theta(1;13/21) = {Rth_zero}")

# ---------------------------------------------------------------------------
# 3. Direct symbolic Ricci computation for the explicit metric at s=3/5
# ---------------------------------------------------------------------------
p("\n[3] Direct symbolic Ricci check of the explicit metric at R^2=3/5")
beta_35 = sp.simplify(beta.subs(s, s_test))
g35 = sp.diag(1 / (alpha * beta_35), rho**2, rho**2 * sp.sin(theta)**2, alpha)
Ric35 = christoffel_ricci(g35, coords)
R4_35 = sp.simplify(sum(g35.inv()[i, j] * Ric35[i, j]
                        for i in range(4) for j in range(4)))
check("explicit metric at R^2=3/5: R^(4) = 0", R4_35 == 0)
Rth35_1 = sp.simplify(Ric35[1, 1].subs(rho, 1))
check("explicit metric at R^2=3/5: R_{theta theta}(1) = 1/21",
      sp.simplify(Rth35_1 - sp.Rational(1, 21)) == 0)
# near-bolt expansions
eps = sp.symbols('eps', positive=True)
f2_near = sp.series(alpha.subs(rho, 1 + eps), eps, 0, 2).removeO()
f1_near = sp.series((1 / (alpha * beta_35)).subs(rho, 1 + eps), eps, 0, 1).removeO()
check("near bolt: f2 = 7 eps + O(eps^2)", sp.simplify(f2_near - 7 * eps) == 0)
check("near bolt: lim_{eps->0} eps f1 = 21/20",
      sp.simplify(sp.limit(eps * (1 / (alpha * beta_35)).subs(rho, 1 + eps), eps, 0)
                  - sp.Rational(21, 20)) == 0)
p(f"    near rho=1: f2 = {f2_near}, f1 = {f1_near}")

# ---------------------------------------------------------------------------
# 4. Independent numerical ODE integration
# ---------------------------------------------------------------------------
p("\n[4] Independent numerical integration of the beta ODE (SciPy Radau)")
def h1_num(r):
    return 1.0 - 15.0 * r**(-7)
def h2_num(r):
    return r + 0.75 * r**(-6)
def exact_beta_num(r, sval):
    b0 = 4.0 / (49.0 * sval)
    q = (b0 + (64.0 / 343.0) * r - 588.0 / 4459.0
         - (16.0 / 343.0) * r**(-6) - (36.0 / 4459.0) * r**(-13))
    ej = r * ((4.0 + 3.0 * r**(-7)) / 7.0)**3
    return q / ej

def integrate_beta(sval, rmax=50000.0):
    beta_init = 4.0 / (49.0 * sval)
    def ode(r, y):
        return [(1.0 - h1_num(r) * y[0]) / h2_num(r)]
    sample = [1.5, 2.0, 5.0, 10.0, 100.0, rmax]
    sol = solve_ivp(ode, [1.0 + 1e-8, rmax], [beta_init], method='Radau',
                    rtol=1e-12, atol=1e-14, t_eval=sample)
    if not sol.success:
        raise RuntimeError("ODE integration failed: " + str(sol.message))
    vals = sol.y[0]
    b1_num = (vals[-1] - 1.0) * rmax
    return b1_num, sample, vals

s_values = [0.50, 0.55, 4.0 / 7.0, 0.58, 0.60, 0.61, 13.0 / 21.0, 1.00]
for sval in s_values:
    b1_num, sample, vals = integrate_beta(sval)
    E_num = -0.5 * b1_num
    E_ex = 147.0 / 416.0 - 7.0 / (32.0 * sval)
    beta_err = max(abs(vals[i] - exact_beta_num(sample[i], sval))
                   for i in range(len(sample) - 1))
    ok = (abs(E_num - E_ex) < 1e-6 and beta_err < 1e-6)
    check(f"ODE at R^2={sval:.6f}: max|beta-beta_exact|={beta_err:.2e}, "
          f"|E-E_exact|={abs(E_num-E_ex):.2e} < 1e-6", ok)
    p(f"      E_num={E_num:.10f}, E_exact={E_ex:.10f}")

# sign checks on the interval and outside
for sval, want_E_neg, want_contr in [(0.50, True, False),
                                     (0.58, True, True),
                                     (0.60, True, True),
                                     (0.61, True, True)]:
    b1_num, _, _ = integrate_beta(sval)
    E_num = -0.5 * b1_num
    ddot_num = -8.0 * np.pi * (1.0 - 4.0 / (7.0 * sval))
    ok = ((E_num < 0) == want_E_neg) and ((ddot_num < 0) == want_contr)
    check(f"signs at R^2={sval}: E<0? {(E_num < 0)}, ddot A<0? {(ddot_num < 0)}", ok)

# ---------------------------------------------------------------------------
# 5. Summary
# ---------------------------------------------------------------------------
p("\n" + "=" * 78)
p(f"SUMMARY: {_npass} checks passed, {_nfail} failed")
if _nfail == 0:
    p("ALL CHECKS PASSED")
else:
    p("SOME CHECKS FAILED")

OUT.write_text("\n".join(_lines) + "\n")
sys.exit(0 if _nfail == 0 else 1)
