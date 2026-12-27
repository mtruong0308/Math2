#!/usr/bin/env python3
# Deterministic verification for:
# "Inertia of the fractional-derivative boundary Hankel form"
# Member m3, swarm smy5apaiy, direction d8.
# Uses sympy (exact symbolic/rational) and mpmath (high precision).
# No randomness; all parameters are fixed.

import sympy as sp
import mpmath as mp

mp.mp.dps = 80
CHECKS = 0

def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        print("FAIL:", msg)
        raise SystemExit(1)
    print("PASS:", msg)

# ----------------------------------------------------------------------
# Exact inertia of a rational symmetric matrix by symmetric congruence
# (Sylvester elimination, with 2x2 zero-diagonal blocks diagonalized by
# the basis change e_a+e_b, e_a-e_b).
# ----------------------------------------------------------------------
def exact_inertia(M):
    n = M.rows
    A = [[sp.Rational(M[i, j]) for j in range(n)] for i in range(n)]
    pos = neg = zero = 0
    rem = list(range(n))
    while rem:
        piv = None
        for i in rem:
            if A[i][i] != 0:
                piv = i
                break
        if piv is not None:
            p = A[piv][piv]
            if p > 0:
                pos += 1
            else:
                neg += 1
            rest = [i for i in rem if i != piv]
            for i in rest:
                for j in rest:
                    A[i][j] = A[i][j] - A[i][piv] * A[piv][j] / p
            rem = rest
        else:
            found = None
            for ii in range(len(rem)):
                for jj in range(ii + 1, len(rem)):
                    if A[rem[ii]][rem[jj]] != 0:
                        found = (rem[ii], rem[jj])
                        break
                if found:
                    break
            if found is None:
                zero += len(rem)
                break
            a, b = found
            c = A[a][b]
            others = [i for i in rem if i not in (a, b)]
            Anew = [row[:] for row in A]
            Anew[a][a] = A[a][a] + 2 * c + A[b][b]
            Anew[b][b] = A[a][a] - 2 * c + A[b][b]
            Anew[a][b] = A[a][a] - A[b][b]
            Anew[b][a] = Anew[a][b]
            for i in others:
                x = A[i][a] + A[i][b]
                y = A[i][a] - A[i][b]
                Anew[i][a] = x
                Anew[a][i] = x
                Anew[i][b] = y
                Anew[b][i] = y
            A = Anew
    return (pos, neg, zero)

def expected_noninteger(alpha, n):
    M = int(mp.floor(alpha))
    k = M // 2
    m = min(n, k + 1)
    if M % 2 == 0:
        return (m, n - m, 0)
    else:
        return (n - m, m, 0)

def expected_integer(M, n):
    if M % 2 == 0:
        k = M // 2
        if n <= k:
            return (0, 0, n)
        if n <= M + 1:
            return (n - k, n - k - 1, M + 1 - n)
        return (k + 1, k, n - (M + 1))
    else:
        k = (M - 1) // 2
        if n <= k:
            return (0, 0, n)
        if n <= M + 1:
            return (n - k - 1, n - k - 1, M + 1 - n)
        return (k + 1, k + 1, n - (M + 1))

def a_m(m, alpha):
    c = (m + 1) // 2
    return -c * (alpha - c + 1) / ((alpha - m) * (alpha - m + 1))

def beta_j(j, alpha):
    return j**2 * (alpha - j + 1)**2 / (
        (alpha - 2*j) * (alpha - 2*j + 1)**2 * (alpha - 2*j + 2)
    )

print("=" * 72)
print("Deterministic verification: fractional-derivative boundary Hankel form")
print("=" * 72)

# ----------------------------------------------------------------------
print("\n[1] Symbolic Beta/difference identity (3.1) and Beta identity (3.3)")
a = sp.Symbol('a')
for k in range(0, 5):
    mk = lambda j: sp.gamma(j + 1) / sp.gamma(j + 1 - a)
    lhs = mk(k) - 2 * mk(k + 1) + mk(k + 2)
    rhs = a * (a - 1) * sp.gamma(k + 1) / sp.gamma(k + 3 - a)
    d = sp.simplify(sp.gammasimp(lhs - rhs))
    check(d == 0, f"(3.1) symbolic for k={k}")
for alpha in [sp.Rational(1, 2), sp.Rational(3, 2), sp.Rational(5, 2)]:
    for k in range(0, 5):
        mk = lambda j: sp.simplify(sp.gamma(j + 1) / sp.gamma(j + 1 - alpha))
        lhs = mk(k) - 2 * mk(k + 1) + mk(k + 2)
        rhs = alpha * (alpha - 1) * sp.gamma(k + 1) / sp.gamma(k + 3 - alpha)
        check(sp.simplify(lhs - rhs) == 0,
              f"(3.1) exact half-integer alpha={alpha}, k={k}")
for avs in ['0.2', '0.7', '1.4', '1.8', '2.3', '3.7']:
    av = mp.mpf(avs)
    for k in range(0, 6):
        mk = lambda j: mp.gamma(j + 1) / mp.gamma(j + 1 - av)
        lhs = mk(k) - 2 * mk(k + 1) + mk(k + 2)
        rhs = av * (av - 1) * mp.gamma(k + 1) / mp.gamma(k + 3 - av)
        if abs((lhs - rhs) / rhs) > mp.mpf('1e-60'):
            check(False, f"(3.1) numeric alpha={avs}, k={k}")
    check(True, f"(3.1) numeric identity alpha={avs}, k=0..5")

# ----------------------------------------------------------------------
print("\n[2] Gauss continued-fraction coefficient specialization (4.2)-(4.4)")
for m in range(1, 15):
    # from MathWorld general formula with a=1,b=0,c=-a
    r = (m + 1) // 2
    if m % 2 == 1:
        A = r * (r - 1 - a) / ((2*r - 2 - a) * (2*r - 1 - a))
    else:
        A = r * (r - 1 - a) / ((2*r - 1 - a) * (2*r - a))
    check(sp.simplify(A - a_m(m, a)) == 0, f"Gauss coefficient a_{m} matches (4.4)")

# contraction beta_j = a_{2j-1} a_{2j}
for j in range(1, 9):
    check(sp.simplify(a_m(2*j - 1, a) * a_m(2*j, a) - beta_j(j, a)) == 0,
          f"beta_{j} = a_{j-1}a_{j} formula (4.15)")

# sign rule (4.13) and unique negative beta_j (4.14)
for M in range(0, 6):
    alpha = sp.Rational(M) + sp.Rational(1, 3)
    for m in range(1, 31):
        val = sp.simplify(a_m(m, alpha))
        if m <= M:
            ok = val < 0
        elif m == M + 1:
            ok = val > 0
        elif m <= 2*M + 2:
            ok = val < 0
        else:
            ok = val > 0
        if not ok:
            check(False, f"sign rule (4.13) fails M={M}, m={m}, alpha={alpha}")
    negs = [j for j in range(1, 13) if sp.simplify(beta_j(j, alpha)) < 0]
    check(negs == [M // 2 + 1],
          f"unique negative beta_j at j=k+1 for M={M} (found {negs})")

# sign of Gamma(1-alpha) = (-1)^M (4.20)
for M in range(0, 6):
    alpha = sp.Rational(M) + sp.Rational(1, 3)
    s = sp.sign(sp.sin(sp.pi * alpha))
    check(int(s) == (-1)**M, f"sign sin(pi alpha)=(-1)^M for M={M}")
    av = mp.mpf(M) + mp.mpf(1) / 3
    gm = mp.gamma(1 - av)
    check((gm > 0 and M % 2 == 0) or (gm < 0 and M % 2 == 1),
          f"Gamma(1-alpha) sign for M={M}")

print("\n[3] S/J-fraction Taylor coefficients reproduce mu_k = k!/(1-alpha)_k")
z = sp.Symbol('z')
for av in [sp.Rational(1, 2), sp.Rational(2, 3), sp.Rational(5, 3),
           sp.Rational(7, 4), sp.Rational(5, 2)]:
    # J-fraction with alpha_0=a_1, beta_j=a_{2j-1}a_{2j}, alpha_j=a_{2j}+a_{2j+1}
    N = 10
    alphas = [sp.simplify(a_m(1, av))]
    betas = [None]
    for j in range(1, N + 1):
        betas.append(sp.simplify(a_m(2*j - 1, av) * a_m(2*j, av)))
        alphas.append(sp.simplify(a_m(2*j, av) + a_m(2*j + 1, av)))
    expr = sp.Integer(0)
    for n in range(N, 0, -1):
        if n == N:
            expr = sp.simplify(betas[n] * z**2 / (1 - alphas[n] * z))
        else:
            expr = sp.simplify(betas[n] * z**2 / (1 - alphas[n] * z - expr))
    F = sp.simplify(1 / (1 - alphas[0] * z - expr))
    ser = sp.series(F, z, 0, 9).removeO()
    ok = True
    for k in range(0, 9):
        mu = sp.factorial(k) / sp.prod([j - av for j in range(1, k + 1)])
        if sp.simplify(ser.coeff(z, k) - mu) != 0:
            ok = False
            break
    check(ok, f"J-fraction with a_m reproduces mu_0..mu_8 for alpha={av}")

# ----------------------------------------------------------------------
print("\n[4] Determinant formula (1.5) against high-precision determinants")
for avs in ['0.2', '0.5', '0.8', '1.3', '1.7', '2.2', '3.4', '4.7', '6.2']:
    av = mp.mpf(avs)
    m0 = 1 / mp.gamma(1 - av)
    for n in range(1, 7):
        H = mp.matrix([[mp.gamma(i + j + 1) / mp.gamma(i + j + 1 - av)
                        for j in range(n)] for i in range(n)])
        d = mp.det(H)
        pf = mp.gamma(1 - av)**(-n)
        for j in range(1, n):
            pf *= beta_j(j, av)**(n - j)
        rel = abs((d - pf) / pf)
        if rel > mp.mpf('1e-50'):
            check(False, f"det formula fails alpha={avs}, n={n}, rel={rel}")
    check(True, f"det formula (1.5) at 80 dps for alpha={avs}, n=1..6")

# ----------------------------------------------------------------------
print("\n[5] Exact rational inertia: alpha=1/2 and alpha=3/2, n=1..10")
for al in [sp.Rational(1, 2), sp.Rational(3, 2)]:
    for n in range(1, 11):
        # sqrt(pi)*m_k is rational for half-integer alpha; positive factor sqrt(pi)
        R = sp.Matrix(n, n, lambda i, j: sp.simplify(
            sp.sqrt(sp.pi) * sp.gamma(i + j + 1) / sp.gamma(i + j + 1 - al)))
        # confirm rationality of entries
        for i in range(n):
            for j in range(n):
                assert R[i, j].is_rational
        inr = exact_inertia(R)
        exp = (1, n - 1, 0) if al == sp.Rational(1, 2) else (n - 1, 1, 0)
        if inr != exp:
            check(False, f"exact inertia alpha={al}, n={n}: got {inr}, expected {exp}")
    check(True, f"exact rational inertia for alpha={al}, n=1..10")

print("\n[6] Exact integer-inertia check of (1.9)-(1.10), M=0..5, n=1..7")
for M in range(0, 6):
    for n in range(1, 8):
        H = sp.Matrix(n, n, lambda i, j: (sp.Integer(0) if i + j < M
                     else sp.Integer(sp.factorial(i + j) // sp.factorial(i + j - M))))
        inr = exact_inertia(H)
        exp = expected_integer(M, n)
        if inr != exp:
            check(False, f"integer inertia M={M}, n={n}: got {inr}, expected {exp}")
    check(True, f"exact integer inertia formula for M={M}, n=1..7")

# ----------------------------------------------------------------------
print("\n[7] High-precision inertia and leading-minor signs, general alpha")
ralpha = [sp.Rational(2, 5), sp.Rational(7, 5), sp.Rational(12, 5),
          sp.Rational(17, 5), sp.Rational(22, 5), sp.Rational(27, 5),
          sp.Rational(1, 3), sp.Rational(4, 3), sp.Rational(7, 3),
          sp.Rational(10, 3), sp.Rational(13, 3), sp.Rational(16, 3)]
for avs in ralpha:
    av = mp.mpf(avs.p) / mp.mpf(avs.q)
    for n in range(1, 6):
        H = mp.matrix([[mp.gamma(i + j + 1) / mp.gamma(i + j + 1 - av)
                        for j in range(n)] for i in range(n)])
        ev, Q = mp.eigsy(H)
        scale = max(abs(e) for e in ev)
        tol = mp.mpf('1e-40') * max(mp.mpf(1), scale)
        pos = sum(1 for e in ev if e > tol)
        neg = sum(1 for e in ev if e < -tol)
        zer = n - pos - neg
        exp = expected_noninteger(av, n)
        if (pos, neg, zer) != exp:
            check(False, f"mpmath inertia alpha={avs}, n={n}: got {(pos,neg,zer)}, expected {exp}")
    check(True, f"high-precision inertia for alpha={avs}, n=1..5")
# leading principal minor signs (4.17) up to n=8
for avs in ['0.3', '0.7', '1.4', '1.9', '2.3', '3.8', '4.4', '5.9']:
    av = mp.mpf(avs)
    for n in range(1, 9):
        M = int(mp.floor(av)); k = M // 2
        G = mp.matrix([[mp.gamma(i + j + 1) / mp.gamma(i + j + 1 - av) /
                        (1 / mp.gamma(1 - av)) for j in range(n)] for i in range(n)])
        # G is H_n^G with mu_0=1
        d = mp.det(G)
        sgn = (d > 0) - (d < 0)
        want = 1 if n <= k + 1 else ((-1)**(n - k - 1))
        if sgn != want:
            check(False, f"minor sign fails alpha={avs}, n={n}: {sgn} vs {want}")
    check(True, f"leading-principal-minor sign rule (4.17) for alpha={avs}, n=1..8")

# ----------------------------------------------------------------------
print("\n[8] Jet-form identity (5.2) at integer orders")
for M in range(0, 7):
    n = min(M + 1, 5)
    coeffs = [sp.Integer((-1)**j * (j + 1)) for j in range(n)]
    def poly_deriv_at1(coeffs, r):
        # derivative of p(x)=sum c_j x^j at x=1, order r
        s = sp.Integer(0)
        for j in range(r, len(coeffs)):
            s += coeffs[j] * sp.factorial(j) / sp.factorial(j - r)
        return s
    H = sp.Matrix(n, n, lambda i, j: (sp.Integer(0) if i + j < M
                 else sp.Integer(sp.factorial(i + j) // sp.factorial(i + j - M))))
    c = sp.Matrix(coeffs)
    qform = (c.T * H * c)[0]
    jet = sum(sp.binomial(M, r) * poly_deriv_at1(coeffs, r) * poly_deriv_at1(coeffs, M - r)
              for r in range(M + 1))
    check(sp.simplify(qform - jet) == 0, f"jet-form identity (5.2) M={M}, n={n}")

# ----------------------------------------------------------------------
print("\n[9] Positive Beta representation (6.1) and finite-part identity (2.7)")
for avs in ['-0.3', '-1.7', '-3.2']:
    av = mp.mpf(avs)
    for k in range(0, 5):
        mk = mp.gamma(k + 1) / mp.gamma(k + 1 - av)
        # numerical quadrature with substitution x = sin^2(theta) to handle endpoint singularity
        val = mp.quad(lambda th: 2 * (mp.sin(th)**(2*k + 1)) *
                      (mp.cos(th)**(-2*av - 1)) /
                      mp.gamma(-av), [0, mp.pi / 2])
        rel = abs((val - mk) / mk)
        if rel > mp.mpf('1e-30'):
            check(False, f"Beta representation fails alpha={avs}, k={k}, rel={rel}")
    check(True, f"Beta representation (6.1) numerically for alpha={avs}")

for avs in ['0.3', '1.4', '2.6']:
    av = mp.mpf(avs)
    for k in range(0, 5):
        fp = mp.beta(k + 1, -av)
        alt = mp.gamma(k + 1) * mp.gamma(-av) / mp.gamma(k + 1 - av)
        check(abs((fp - alt) / alt) < mp.mpf('1e-70'),
              f"finite-part Beta identity (2.7) alpha={avs}, k={k}")

# ----------------------------------------------------------------------
print("\n[10] Riemann-Liouville monomial identity D^alpha x^k|_{x=1}=m_k (2.2)")
for avs in ['0.3', '0.7']:
    av = mp.mpf(avs)
    for k in range(0, 5):
        # 0<alpha<1: D^alpha f(1) = (1/Gamma(1-alpha)) d/dx int_0^x (x-t)^{-alpha} t^k dt at x=1
        # for k=0: x^{-alpha}/Gamma(1-alpha); for k>=1: derivative = k * int_0^1 (1-t)^{-alpha} t^{k-1} dt
        if k == 0:
            val = 1 / mp.gamma(1 - av)
        else:
            val = k / mp.gamma(1 - av) * mp.beta(k, 1 - av)
        mk = mp.gamma(k + 1) / mp.gamma(k + 1 - av)
        check(abs((val - mk) / mk) < mp.mpf('1e-60'),
              f"RL monomial identity alpha={avs}, k={k}")

# ----------------------------------------------------------------------
print("\n" + "=" * 72)
print(f"TOTAL CHECKS: {CHECKS}")
print("ALL CHECKS PASSED")
print("=" * 72)
