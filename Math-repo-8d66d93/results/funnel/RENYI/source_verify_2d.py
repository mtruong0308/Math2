#!/usr/bin/env python3
"""
Deterministic verification for:
  "Sharp Renyi-entropy concavity threshold on 2x2 density matrices"
Member m7, swarm smy530777.

Numerical checks corroborate the analytic proof in report.md; they do not replace it.
"""

import math
from fractions import Fraction

import numpy as np
import sympy as sp
import mpmath as mp

mp.mp.dps = 80
np.random.seed(20241226)


def check(label, condition, detail=""):
    status = "PASS" if condition else "FAIL"
    print(f"[{status}] {label}" + (f": {detail}" if detail else ""))
    if not condition:
        raise AssertionError(label)


# ---------------------------------------------------------------------------
# 1. Exact algebraic identities
# ---------------------------------------------------------------------------
print("=== 1. Exact algebraic identities ===")

r, q, x, y, s = sp.symbols('r q x y s', positive=True)

# N is the numerator in A^2 L'' = q N, with A=x^q+y^q, x=1+r, y=1-r.
Axy = x**q + y**q
N_xy = (q - 1)*Axy*(x**(q - 2) + y**(q - 2)) - q*(x**(q - 1) - y**(q - 1))**2
Lpp_formula = q*(q - 1)*(x**(q - 2) + y**(q - 2))/Axy \
              - q**2*(x**(q - 1) - y**(q - 1))**2/Axy**2
G_xy = (q - 1)*(x/y + y/x) + 2*q - ((x/y)**(q - 1) + (y/x)**(q - 1))

id_formula = sp.simplify(Axy**2*Lpp_formula - q*N_xy)
print("A^2 L'' - q N =", id_formula)
check("second-derivative algebra A^2 L'' = q N", id_formula == 0)

id_factor = sp.simplify(N_xy - (x*y)**(q - 1)*G_xy)
print("N - (xy)^(q-1) G_{q-1}(x/y) =", id_factor)
check("factorization N=(xy)^(q-1) G_{q-1}(x/y)", id_factor == 0)

G_s_xy = s*(x/y + y/x) + 2*(s + 1) - ((x/y)**s + (y/x)**s)
check("G_{q-1} rewritten with s=q-1",
      sp.simplify(G_xy.subs(q, s + 1) - G_s_xy) == 0)

# Verify that the displayed formula for L'' is the actual second derivative
# of L(r)=log((1+r)^q+(1-r)^q), for several rational q (r>0, 0<r<1 branch).
for qv in [sp.Rational(1, 2), sp.Rational(3, 2), sp.Integer(2),
           sp.Integer(3), sp.Rational(7, 3)]:
    A_r = (1 + r)**qv + (1 - r)**qv
    Lpp_actual = sp.diff(sp.log(A_r), r, 2)
    candidate = Lpp_formula.subs({q: qv, x: 1 + r, y: 1 - r})
    diff_q = sp.simplify(sp.together(Lpp_actual - candidate))
    check(f"L'' formula matches differentiation at q={qv}", diff_q == 0,
          f"difference={diff_q}")

# Exact endpoint formulas q=1 and q=2.
h1 = -((1 + r)/2)*sp.log((1 + r)/2) - ((1 - r)/2)*sp.log((1 - r)/2)
h1pp = sp.simplify(sp.diff(h1, r, 2))
print("h_1'' =", h1pp)
check("h_1'' = -1/(1-r^2)", sp.simplify(h1pp + 1/(1 - r**2)) == 0)

T2 = ((1 + r)/2)**2 + ((1 - r)/2)**2
h2 = -sp.log(T2)
h2pp = sp.simplify(sp.diff(h2, r, 2))
print("h_2 =", sp.simplify(h2), "; h_2'' =", h2pp)
check("h_2 = -log((1+r^2)/2)", sp.simplify(h2 + sp.log((1 + r**2)/2)) == 0)
check("h_2'' = -2(1-r^2)/(1+r^2)^2",
      sp.simplify(h2pp + 2*(1 - r**2)/(1 + r**2)**2) == 0)

# ---------------------------------------------------------------------------
# 2. Sign lemma for G_s(t)
# ---------------------------------------------------------------------------
print("\n=== 2. Sign lemma for G_s(t) ===")

def G_mp(sv, tv):
    return sv*(tv + 1/tv) + 2*(sv + 1) - (tv**sv + tv**(-sv))

# -1 < s < 0 : G_s(t) <= 4s < 0
count = 0
for sv in [-0.9, -0.5, -0.1]:
    for tv in [1.01, 1.1, 2, 5, 20, 100]:
        svm, tvm = mp.mpf(sv), mp.mpf(tv)
        val = G_mp(svm, tvm)
        assert val < 0 and val <= 4*svm + mp.mpf('1e-40')
        count += 1
print(f"PASS: {count} tests of G_s(t) <= 4s < 0 for -1<s<0")

# 0 < s <= 1 : G_s(t) >= 4s > 0
count = 0
for sv in [0.05, 0.25, 0.5, 0.9, 1.0]:
    for tv in [1.01, 1.1, 2, 5, 20, 100]:
        svm, tvm = mp.mpf(sv), mp.mpf(tv)
        val = G_mp(svm, tvm)
        assert val >= 4*svm - mp.mpf('1e-40') and val > 0
        count += 1
print(f"PASS: {count} tests of G_s(t) >= 4s > 0 for 0<s<=1")

# s > 1 : the explicit t threshold from the proof gives G_s(t) < 0
count = 0
for sv in [1.1, 1.5, 2.0, 3.0, 5.0]:
    smp = mp.mpf(sv)
    t0 = max(mp.mpf(1), (4*smp)**(1/(smp - 1)), 1 + 1/smp)
    tv = max(mp.mpf('1.01'), t0*mp.mpf('1.01'))
    val = G_mp(smp, tv)
    assert val < 0
    count += 1
print(f"PASS: {count} tests of G_s(t) < 0 for s>1 above the explicit threshold")

# ---------------------------------------------------------------------------
# 3. Sign of h_q'' on 0<r<1 for 0<q<=2
# ---------------------------------------------------------------------------
print("\n=== 3. Sign of h_q'' and monotonicity on 0<r<1 ===")

def h_q_mp(qv, rv):
    return (qv*mp.log(2) - mp.log((1 + rv)**qv + (1 - rv)**qv))/(qv - 1)

def h_q_pp_mp(qv, rv):
    xv, yv = 1 + rv, 1 - rv
    Av = xv**qv + yv**qv
    Lpp = qv*(qv - 1)*(xv**(qv - 2) + yv**(qv - 2))/Av \
          - qv**2*(xv**(qv - 1) - yv**(qv - 1))**2/Av**2
    return -Lpp/(qv - 1)

def h_q_p_mp(qv, rv):
    xv, yv = 1 + rv, 1 - rv
    Av = xv**qv + yv**qv
    Lp = qv*(xv**(qv - 1) - yv**(qv - 1))/Av
    return -Lp/(qv - 1)

rgrid = [mp.mpf(k)/100 for k in range(1, 100)]
qgrid = ['0.1', '0.25', '0.5', '0.75', '0.9',
         '1.1', '1.25', '1.5', '1.75', '1.9', '2.0']
for qs in qgrid:
    qv = mp.mpf(qs)
    max_hpp = max(h_q_pp_mp(qv, rv) for rv in rgrid)
    max_hp = max(h_q_p_mp(qv, rv) for rv in rgrid)
    print(f"q={qs:>4}: max h_q'' = {mp.nstr(max_hpp, 10)}, "
          f"max h_q' = {mp.nstr(max_hp, 10)}")
    check(f"h_q''<0 on the r-grid for q={qs}", max_hpp < 0)
    check(f"h_q'(0)=0 for q={qs}", abs(h_q_p_mp(qv, mp.mpf(0))) < mp.mpf('1e-60'))
    check(f"h_q'<0 on the r-grid for q={qs}", max_hp < 0)

h1pp_mp = lambda rv: -1/(1 - rv**2)
h1p_mp = lambda rv: mp.mpf('0.5')*mp.log((1 - rv)/(1 + rv))
max_h1pp = max(h1pp_mp(rv) for rv in rgrid)
max_h1p = max(h1p_mp(rv) for rv in rgrid)
print(f"q=   1: max h_1'' = {mp.nstr(max_h1pp, 10)}, "
      f"max h_1' = {mp.nstr(max_h1p, 10)}")
check("h_1''<0 on the r-grid", max_h1pp < 0)
check("h_1'(0)=0", abs(h1p_mp(mp.mpf(0))) < mp.mpf('1e-70'))
check("h_1'<0 on the r-grid", max_h1p < 0)

# ---------------------------------------------------------------------------
# 4. q > 2 : convexity of h_q near r=1
# ---------------------------------------------------------------------------
print("\n=== 4. Convexity of h_q near r=1 for q>2 ===")

for qs in ['2.01', '2.1', '2.5', '3', '4', '5']:
    qv = mp.mpf(qs)
    rv = mp.mpf('0.999')
    val = h_q_pp_mp(qv, rv)
    print(f"q={qs:>4}: h_q''(0.999) = {mp.nstr(val, 10)}")
    check(f"h_q''(0.999)>0 for q={qs}", val > 0)

# ---------------------------------------------------------------------------
# 5. Direct matrix computation and random-pair concavity for 0<q<=2
# ---------------------------------------------------------------------------
print("\n=== 5. Direct matrix computation and concavity for 0<q<=2 ===")

paulis = [
    np.array([[0, 1], [1, 0]], dtype=complex),
    np.array([[0, -1j], [1j, 0]], dtype=complex),
    np.array([[1, 0], [0, -1]], dtype=complex),
]
I2 = np.eye(2, dtype=complex)

def rho_from_bloch(v):
    return 0.5*(I2 + v[0]*paulis[0] + v[1]*paulis[1] + v[2]*paulis[2])

def renyi_np(rho, alpha):
    w = np.linalg.eigvalsh(rho)
    w = np.clip(w, 0.0, None)
    if abs(alpha - 1.0) < 1e-13:
        pos = w > 0
        return -np.sum(w[pos]*np.log(w[pos]))
    T = np.sum(w**alpha)
    return np.log(T)/(1.0 - alpha)

def h_np(r, alpha):
    p = (1.0 + r)/2.0
    qq = 1.0 - p
    if abs(alpha - 1.0) < 1e-13:
        if p == 0.0 or qq == 0.0:
            return 0.0
        return -p*math.log(p) - qq*math.log(qq)
    return math.log(p**alpha + qq**alpha)/(1.0 - alpha)

rng = np.random.default_rng(123456789)
alphas = [0.2, 0.5, 0.8, 1.0, 1.2, 1.5, 1.8, 2.0]

max_formula_err = 0.0
for _ in range(100):
    direction = rng.normal(size=3)
    direction /= np.linalg.norm(direction)
    radius = rng.uniform(0.0, 0.999)
    rho = rho_from_bloch(direction*radius)
    w = np.linalg.eigvalsh(rho)
    rr = abs(w[1] - w[0])
    for alpha in alphas:
        err = abs(renyi_np(rho, alpha) - h_np(rr, alpha))
        max_formula_err = max(max_formula_err, err)
print("max |S_alpha(rho)-h_alpha(r(rho))| over random qubit states =",
      f"{max_formula_err:.3e}")
check("matrix entropy equals h_alpha(rho) formula", max_formula_err < 1e-11)

def random_density(gen, mix=0.02):
    A = gen.normal(size=(2, 2)) + 1j*gen.normal(size=(2, 2))
    X = A @ A.conj().T
    X /= np.trace(X)
    rho = (1.0 - mix)*X + mix*I2/2.0
    rho = 0.5*(rho + rho.conj().T)
    rho /= np.trace(rho)
    return rho

min_slack_by_alpha = {}
for alpha in alphas:
    min_slack = float('inf')
    for trial in range(150):
        rho = random_density(rng)
        sigma = random_density(rng)
        for t in [0.25, 0.5, 0.75]:
            mid = (1.0 - t)*rho + t*sigma
            slack = renyi_np(mid, alpha) - ((1.0 - t)*renyi_np(rho, alpha)
                                             + t*renyi_np(sigma, alpha))
            min_slack = min(min_slack, slack)
    min_slack_by_alpha[alpha] = min_slack
    print(f"q={alpha:>4}: minimum concavity slack over 150 random pairs = "
          f"{min_slack:.3e}")
    check(f"random concavity slacks >= -1e-9 for q={alpha}", min_slack > -1e-9)

# ---------------------------------------------------------------------------
# 6. Explicit nonconcavity family for q>2
# ---------------------------------------------------------------------------
print("\n=== 6. Explicit nonconcavity family for q>2 ===")

# rho = diag(1,0), sigma = diag(1-eps, eps); midpoint = diag(1-eps/2, eps/2).
# Then r(mid)=1-eps, r(sigma)=1-2*eps, and
# D_q(eps) = S_q(mid) - (S_q(rho)+S_q(sigma))/2 = E_q(eps)/(2(q-1)),
# E_q(eps) = log((1-eps)^q+eps^q) - 2 log((1-eps/2)^q+(eps/2)^q).
def S_diag_mp(p_eig, qv):
    """S_q(diag(p_eig,1-p_eig)) for q != 1."""
    return -mp.log(p_eig**qv + (1 - p_eig)**qv)/(qv - 1)

for qs in ['2.001', '2.01', '2.1', '2.5', '3', '4', '5']:
    qv = mp.mpf(qs)
    ep = mp.mpf('1e-4')
    E = mp.log((1 - ep)**qv + ep**qv) - 2*mp.log((1 - ep/2)**qv + (ep/2)**qv)
    D = E/(2*(qv - 1))
    D_direct = S_diag_mp(1 - ep/2, qv) - mp.mpf('0.5')*(0 + S_diag_mp(1 - ep, qv))
    assert abs(D - D_direct) < mp.mpf('1e-60')
    print(f"q={qs:>5}, eps=1e-4: E={mp.nstr(E, 10)}, D={mp.nstr(D, 10)}")
    check(f"explicit nonconcavity D<0 for q={qs}", D < 0)

# Crude explicit upper bound used in the proof of the explicit epsilon_q:
# E_q(eps) <= -q*eps^2/4 + q*eps^3/6 + (2*eps)^q for 0<eps<1/2.
count = 0
for qs in ['2.01', '2.5', '3', '5', '10', '50']:
    qv = mp.mpf(qs)
    for eps in ['0.001', '0.01', '0.1', '0.4']:
        ep = mp.mpf(eps)
        E = mp.log((1 - ep)**qv + ep**qv) - 2*mp.log((1 - ep/2)**qv + (ep/2)**qv)
        rhs = -qv*ep**2/4 + qv*ep**3/6 + (2*ep)**qv
        assert E <= rhs + mp.mpf('1e-40')
        count += 1
print(f"PASS: explicit upper bound on E_q(eps) holds in {count} tests")

# Reproduce the archived order-3 rational counterexample exactly.
T_rho = Fraction(1, 10)**3 + Fraction(9, 10)**3
T_sig = Fraction(1, 4)**3 + Fraction(3, 4)**3
T_mid = Fraction(7, 40)**3 + Fraction(33, 40)**3
diff_exact = T_mid**2 - T_rho*T_sig
print("Archived q=3 rational check: T(7/40)^2 - T(1/10)T(1/4) =", diff_exact)
check("archived q=3 T_mid^2 - T_rho T_sigma = 5049/2560000",
      diff_exact == Fraction(5049, 2560000))

S_rho = mp.mpf('-0.5')*mp.log(mp.mpf(T_rho.numerator)/T_rho.denominator)
S_sig = mp.mpf('-0.5')*mp.log(mp.mpf(T_sig.numerator)/T_sig.denominator)
S_mid = mp.mpf('-0.5')*mp.log(mp.mpf(T_mid.numerator)/T_mid.denominator)
D3 = S_mid - (S_rho + S_sig)/2
print("S_3(mid)-average S_3 =", mp.nstr(D3, 12))
check("archived q=3 counterexample has D<0", D3 < 0)

# ---------------------------------------------------------------------------
# 7. Boundary order q=2 exact formula
# ---------------------------------------------------------------------------
print("\n=== 7. Boundary order q=2 ===")
for rv in [0.0, 0.2, 0.5, 0.8, 0.99]:
    rmp = mp.mpf(rv)
    lhs = h_q_mp(mp.mpf(2), rmp)
    rhs = -mp.log((1 + rmp**2)/2)
    check(f"q=2 formula at r={rv}", abs(lhs - rhs) < mp.mpf('1e-70'))

print("\nALL CHECKS PASSED")
