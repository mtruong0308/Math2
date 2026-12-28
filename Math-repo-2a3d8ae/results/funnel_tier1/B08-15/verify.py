#!/usr/bin/env python3
"""
Deterministic verification for
"Extended-source magnification of the d-dimensional fractional point lens:
 exact transport identity, exact ball formula, and the sharp order threshold s=1"
Member m7, swarm smy57rzgn.

Uses only exact symbolic algebra (sympy) and deterministic high-precision
bisection/Gauss-Legendre quadrature (mpmath).  No random numbers.
"""
import sympy as sp
import mpmath as mp

mp.mp.dps = 80

def ok(label):
    print("OK:", label)

def require(cond, msg):
    if not cond:
        raise AssertionError(msg)

# ----------------------------------------------------------------------
print("=== 1. Symbolic transport Jacobian cancellation ===")
# ----------------------------------------------------------------------
p, d, y, x = sp.symbols('p d y x', positive=True)
q = p + 1

mu_plus = 1 / ((1 + p*y**(-q)) * (1 - y**(-q))**(d - 1))
u_plus = y - y**(-p)
expr_plus = sp.simplify(mu_plus * u_plus**(d - 1) * sp.diff(u_plus, y) - y**(d - 1))
require(expr_plus == 0, "positive-branch transport cancellation failed")
ok("positive branch: mu_+(y) u^{d-1} (du/dy) = y^{d-1}")

mu_minus = 1 / ((1 + p*x**(-q)) * (x**(-q) - 1)**(d - 1))
u_minus = x**(-p) - x
abs_du_dx = 1 + p*x**(-q)
expr_minus = sp.simplify(mu_minus * u_minus**(d - 1) * abs_du_dx - x**(d - 1))
require(expr_minus == 0, "negative-branch transport cancellation failed")
ok("negative branch: |mu_-(x)| u^{d-1} |du/dx| = x^{d-1}")

# ----------------------------------------------------------------------
print("=== 2. Symbolic small-radius Taylor expansion ===")
# ----------------------------------------------------------------------
t = sp.Symbol('t')
a1 = 1/(p + 1)
a2 = p/(2*(p + 1)**2)
a3 = p*(p**2 - 1)/(3*(p + 1)**4)
yt = 1 + a1*t + a2*t**2 + a3*t**3
ser = sp.series(yt - yt**(-p) - t, t, 0, 4).removeO().expand()
for k in (1, 2, 3):
    require(sp.simplify(ser.coeff(t, k)) == 0,
            f"Taylor coefficient order {k} does not solve y - y^(-p) = t")
ok("inverse-function Taylor coefficients a1, a2, a3 satisfy the defining equation to O(t^4)")

# Symbolic odd part y(t)^d - y(-t)^d up to t^3, with symbolic integer-symbol d.
def trunc_poly(expr, n):
    expr = sp.expand(expr)
    poly = sp.Poly(expr, t)
    return sum(c * t**k for (k,), c in poly.terms() if k < n)

def pow_symbolic_d(expr, n=5):
    u = sp.expand(expr - 1)
    val = sp.Integer(0)
    uk = sp.Integer(1)
    for k in range(n):
        if k > 0:
            uk = trunc_poly(uk * u, n)
        val += sp.expand_func(sp.binomial(d, k)) * uk
    return trunc_poly(val, n)

diff_series = sp.expand(pow_symbolic_d(yt, 5) - pow_symbolic_d(yt.subs(t, -t), 5))
coeff_t1 = sp.simplify(diff_series.coeff(t, 1))
coeff_t3 = sp.simplify(diff_series.coeff(t, 3))
require(sp.simplify(coeff_t1 - 2*d/(p + 1)) == 0,
        "leading odd coefficient mismatch")
B_expected = d*(d + p - 2)*(d + 2*p - 1)/(3*(p + 1)**3)
require(sp.simplify(coeff_t3 - B_expected) == 0,
        "cubic odd coefficient mismatch")
ok("odd expansion: Y^d - X^d = 2d/(p+1) t + d(d+p-2)(d+2p-1)/(3(p+1)^3) t^3 + O(t^5)")

# ----------------------------------------------------------------------
print("=== 3. Symbolic derivative sign identity at p = d ===")
# ----------------------------------------------------------------------
Y, X = sp.symbols('Y X', positive=True)
q_d = d + 1
DY = 1 + d*Y**(-q_d)
DX = 1 + d*X**(-q_d)
RY = Y - Y**(-d)
RX = X**(-d) - X
lhs = RY*Y**(d - 1)/DY - Y**d + RX*X**(d - 1)/DX + X**d
rhs = (d + 1)*(X**(-1)/DX - Y**(-1)/DY)
require(sp.simplify(lhs - rhs) == 0,
        "derivative sign bracket identity failed")
ok("bracket identity: R Y^{d-1}/D_Y - Y^d + R X^{d-1}/D_X + X^d = (d+1)[X^{-1}/D_X - Y^{-1}/D_Y]")

require(sp.simplify(X**(-1)/DX - X**d/(X**(d + 1) + d)) == 0,
        "identification with phi(X) failed")
require(sp.simplify(Y**(-1)/DY - Y**d/(Y**(d + 1) + d)) == 0,
        "identification with phi(Y) failed")
ok("bracket converts to (d+1)[phi(X)-phi(Y)] with phi(t)=t^d/(t^(d+1)+d)")

phi = t**d/(t**(d + 1) + d)
phi_prime_target = t**(d - 1)*(d**2 - t**(d + 1))/(t**(d + 1) + d)**2
require(sp.simplify(sp.diff(phi, t) - phi_prime_target) == 0,
        "phi'(t) formula failed")
ok("phi'(t) = t^(d-1)(d^2 - t^(d+1))/(t^(d+1)+d)^2")

# ----------------------------------------------------------------------
print("=== 4. Deterministic high-precision root solver ===")
# ----------------------------------------------------------------------
def bisect(f, a, b, iters=320):
    a = mp.mpf(a)
    b = mp.mpf(b)
    fa = f(a)
    fb = f(b)
    if fa == 0:
        return a
    if fb == 0:
        return b
    require(fa * fb < 0, "bisection bracket failure")
    for _ in range(iters):
        m = (a + b) / 2
        fm = f(m)
        if fm == 0:
            return m
        if fa * fm < 0:
            b = m
            fb = fm
        else:
            a = m
            fa = fm
    return (a + b) / 2

def yroot(tval, pval):
    """Unique positive root of y - y^{-p} = tval, for any real tval."""
    tval = mp.mpf(tval)
    pval = mp.mpf(pval)
    if tval == 0:
        return mp.mpf(1)
    if tval > 0:
        # root lies in (1, 1+tval)
        return bisect(lambda yy: yy - yy**(-pval) - tval,
                      mp.mpf(1), mp.mpf(1) + tval)
    Rpos = -tval
    # root lies in ((R+1)^{-1/p}, 1)
    lo = (Rpos + 1)**(-1/pval)
    return bisect(lambda yy: yy - yy**(-pval) - tval, lo, mp.mpf(1))

def xroot(Rval, pval):
    """Unique root in (0,1) of x^{-p} - x = Rval; solved directly."""
    Rval = mp.mpf(Rval)
    pval = mp.mpf(pval)
    lo = (Rval + 1)**(-1/pval)
    return bisect(lambda xx: xx**(-pval) - xx - Rval, lo, mp.mpf(1))

def Mball(Rval, pval, dval):
    Rval = mp.mpf(Rval)
    pval = mp.mpf(pval)
    dval = mp.mpf(dval)
    Yv = yroot(Rval, pval)
    Xv = yroot(-Rval, pval)
    return (Yv**dval - Xv**dval) / Rval**dval

def mu_tot(uval, pval, dval):
    uval = mp.mpf(uval)
    pval = mp.mpf(pval)
    dval = mp.mpf(dval)
    qval = pval + 1
    Yv = yroot(uval, pval)
    Xv = yroot(-uval, pval)
    mup = 1/((1 + pval*Yv**(-qval)) * (1 - Yv**(-qval))**(dval - 1))
    mum = 1/((1 + pval*Xv**(-qval)) * (Xv**(-qval) - 1)**(dval - 1))
    return mup + mum

# Root symmetry X(R) = y(-R) checked against direct bisection.
for pval in ['1', '1.5', '2.5', '3.5']:
    for Rstr in ['0.1', '1', '10', '100']:
        Rv = mp.mpf(Rstr)
        pv = mp.mpf(pval)
        diff = abs(yroot(-Rv, pv) - xroot(Rv, pv))
        require(diff < mp.mpf('1e-65'), "root symmetry check failed")
ok("root symmetry X(R)=y(-R) verified on deterministic grid (direct solve)")

# ----------------------------------------------------------------------
print("=== 5. Exact GR endpoint d=2, s=2 (p=1) ===")
# ----------------------------------------------------------------------
for Rstr in ['0.01', '0.1', '1', '10', '1000']:
    Rv = mp.mpf(Rstr)
    val = Mball(Rv, '1', '2')
    exact = mp.sqrt(1 + 4/Rv**2)
    require(abs(val - exact) < mp.mpf('1e-60')*exact,
            "GR uniform-disk formula failed")
ok("d=2, s=2: M(R) = sqrt(1 + 4/R^2) to 60+ digits")
ok("d=2, s=2: small/large limits M(R) ~ 2/R and 1 + 2/R^2 confirmed by formula")

# ----------------------------------------------------------------------
print("=== 6. Small-radius asymptotic coefficient ===")
# ----------------------------------------------------------------------
small_pairs = [(2, '0.5'), (2, '1.0'), (2, '1.5'), (3, '0.5'),
               (3, '1.0'), (3, '2.5'), (4, '2.0')]
Rsmall = mp.mpf('1e-4')
for dv, sstr in small_pairs:
    sv = mp.mpf(sstr)
    pv = dv + 1 - sv
    c_pred = (dv + pv - 2)*(dv + 2*pv - 1)/(6*(pv + 1)**2)
    lead = (2*dv/(pv + 1)) * Rsmall**(-(dv - 1))
    Mv = Mball(Rsmall, pv, dv)
    c_num = (Mv/lead - 1)/Rsmall**2
    rel = abs(c_num - c_pred) / abs(c_pred)
    require(rel < mp.mpf('1e-5'),
            f"small-R coefficient mismatch for d={dv}, s={sstr}: rel={rel}")
    print(f"    d={dv}, s={sstr}, p={mp.nstr(pv,8)}: c_num={mp.nstr(c_num,18)}, c_pred={mp.nstr(c_pred,18)}")
ok("small-R expansion coefficient verified for all sampled regimes")

# ----------------------------------------------------------------------
print("=== 7. Large-radius master expansion and case coefficients ===")
# ----------------------------------------------------------------------
Rlarge = mp.mpf('1e6')
large_pairs = [(2, '0.5'), (2, '0.8'), (2, '1.0'), (2, '1.5'), (2, '2.0'),
               (3, '0.5'), (3, '1.0'), (3, '2.0'), (3, '2.5'), (3, '3.0'),
               (4, '0.5'), (4, '2.0'), (4, '4.0')]
for dv, sstr in large_pairs:
    sv = mp.mpf(sstr)
    pv = dv + 1 - sv
    Eplus = pv + 1
    Eminus = dv*(1 + 1/pv)
    Mv = Mball(Rlarge, pv, dv)
    pred = 1 + dv*Rlarge**(-Eplus) - Rlarge**(-Eminus)
    delta = abs(Mv - pred)
    scale = abs(Mv - 1)
    require(scale > 0, "unexpected exact unit magnification")
    require(delta < mp.mpf('1e-5')*scale,
            f"large-R master expansion mismatch for d={dv}, s={sstr}: rel={delta/scale}")
ok("large-R master expansion 1 + d R^{-(p+1)} - R^{-d(1+1/p)} + errors verified")

# Explicit leading coefficient checks in the three regimes.
for dv, sstr, expected_kind in [(2, '0.5', 'neg'), (3, '0.5', 'neg'),
                                (2, '1.0', 'crit'), (3, '1.0', 'crit'),
                                (2, '1.5', 'pos'), (3, '2.5', 'pos')]:
    sv = mp.mpf(sstr)
    pv = dv + 1 - sv
    Eplus = pv + 1
    Eminus = dv*(1 + 1/pv)
    Mv = Mball(Rlarge, pv, dv)
    if expected_kind == 'neg':
        ratio = (Mv - 1)/(-Rlarge**(-Eminus))
        require(abs(ratio - 1) < mp.mpf('2e-3'),
                f"s<1 leading coefficient failed for d={dv}, s={sstr}")
    elif expected_kind == 'crit':
        ratio = (Mv - 1)/((dv - 1)*Rlarge**(-(dv + 1)))
        require(abs(ratio - 1) < mp.mpf('2e-3'),
                f"s=1 leading coefficient failed for d={dv}")
    else:
        ratio = (Mv - 1)/(dv*Rlarge**(-Eplus))
        require(abs(ratio - 1) < mp.mpf('1e-2'),
                f"s>1 leading coefficient failed for d={dv}, s={sstr}")
ok("three large-R sign/coefficient regimes verified numerically")

# ----------------------------------------------------------------------
print("=== 8. Global positivity for s >= 1 on deterministic grids ===")
# ----------------------------------------------------------------------
Rgrid = [mp.mpf('1e-3'), mp.mpf('1e-2'), mp.mpf('0.1'), mp.mpf('0.5'),
         mp.mpf('1'), mp.mpf('2'), mp.mpf('5'), mp.mpf('10'), mp.mpf('100')]
positivity_cases = [(2, ['1', '1.2', '1.5', '1.9', '2']),
                    (3, ['1', '1.5', '2', '2.5', '3']),
                    (4, ['1', '2', '3.5', '4'])]
count = 0
for dv, orders in positivity_cases:
    for sstr in orders:
        sv = mp.mpf(sstr)
        pv = dv + 1 - sv
        for Rv in Rgrid:
            Mv = Mball(Rv, pv, dv)
            require(Mv > 1 + mp.mpf('1e-25'),
                    f"global positivity failed for d={dv}, s={sstr}, R={mp.nstr(Rv,8)}")
            count += 1
ok(f"global positivity M>1 for s>=1 verified on {count} deterministic (d,s,R) points")

# ----------------------------------------------------------------------
print("=== 9. Demagnification for 0 < s < 1 and explicit R0 ===")
# ----------------------------------------------------------------------
demag_cases = [(2, '0.2'), (2, '0.5'), (2, '0.8'),
               (3, '0.2'), (3, '0.5'),
               (4, '0.2'), (4, '0.5'), (4, '0.8')]
for dv, sstr in demag_cases:
    sv = mp.mpf(sstr)
    pv = dv + 1 - sv
    Eplus = pv + 1
    Eminus = dv*(1 + 1/pv)
    # small R is magnified
    Msmall = Mball(mp.mpf('0.01'), pv, dv)
    require(Msmall > 1, f"small-R magnification failed for d={dv}, s={sstr}")
    # explicit R0 from Corollary 4.4
    base = mp.mpf(dv) * mp.power(2, mp.mpf(dv - 1) + mp.mpf(dv)/pv)
    expo = pv / ((pv + 1)*(pv - dv))
    R0 = max(mp.mpf(1), mp.power(base, expo))
    Rtest = R0 * mp.mpf('1.01')
    # check the algebraic inequality used to choose R0
    lhs = base * mp.power(Rtest, Eminus - Eplus)
    require(lhs < 1, f"R0 inequality failed for d={dv}, s={sstr}")
    Mtest = Mball(Rtest, pv, dv)
    require(Mtest < 1, f"explicit demagnification threshold failed for d={dv}, s={sstr}")
    # large-R check
    Ml = Mball(Rlarge, pv, dv)
    require(Ml < 1, f"large-R demagnification failed for d={dv}, s={sstr}")
    print(f"    d={dv}, s={sstr}, p={mp.nstr(pv,6)}: R0={mp.nstr(R0,8)}, M(1.01 R0)-1={mp.nstr(Mtest-1,10)}, M(1e6)-1={mp.nstr(Ml-1,10)}")
ok("explicit R0 bound and large-R demagnification verified for 0<s<1 cases")

# ----------------------------------------------------------------------
print("=== 10. Annulus formula vs independent Gauss-Legendre quadrature ===")
# ----------------------------------------------------------------------
nodes, weights = mp.gauss_quadrature(56, 'legendre')
annulus_tests = [(2, '1.5', '0.5', '1.5'), (3, '2.2', '0.2', '1.2')]
for dv, pstr, R1str, R2str in annulus_tests:
    pv = mp.mpf(pstr)
    R1 = mp.mpf(R1str)
    R2 = mp.mpf(R2str)
    # quadrature of int_{R1}^{R2} mu_tot(u) u^{d-1} du
    a = (R2 - R1)/2
    b = (R1 + R2)/2
    quad_int = mp.mpf(0)
    for node, weight in zip(nodes, weights):
        u = a*node + b
        quad_int += weight * a * mu_tot(u, pv, dv) * u**(dv - 1)
    # exact annulus numerator via image-plane substitution
    Y1 = yroot(R1, pv); Y2 = yroot(R2, pv)
    X1 = yroot(-R1, pv); X2 = yroot(-R2, pv)
    exact_M = (Y2**dv - Y1**dv + X1**dv - X2**dv)/(R2**dv - R1**dv)
    quad_M = quad_int / ((R2**dv - R1**dv)/(dv*1.0))
    rel = abs(quad_M - exact_M)/abs(exact_M)
    require(rel < mp.mpf('1e-25'), f"annulus quadrature mismatch: rel={rel}")
    print(f"    d={dv}, p={pstr}: exact M={mp.nstr(exact_M,22)}, quadrature rel diff={mp.nstr(rel,4)}")
ok("annulus formula (3.3) agrees with independent Gauss-Legendre quadrature")

# ----------------------------------------------------------------------
print("=== 11. Selected numerical illustrations ===")
# ----------------------------------------------------------------------
illustrations = [
    (2, '0.5', '5', '<1'),
    (2, '1', '1', '>1'),
    (2, '1.5', '1', '>1'),
    (3, '0.5', '10', '<1'),
    (3, '2', '1', '>1'),
]
for dv, sstr, Rstr, sign in illustrations:
    sv = mp.mpf(sstr)
    pv = dv + 1 - sv
    val = Mball(mp.mpf(Rstr), pv, dv)
    if sign == '<1':
        require(val < 1, "illustration sign failed")
    else:
        require(val > 1, "illustration sign failed")
    print(f"    d={dv}, s={sstr}, R={Rstr}: M = {mp.nstr(val,16)} ({sign})")
ok("selected numerical illustrations verified")

print("ALL CHECKS PASSED")
