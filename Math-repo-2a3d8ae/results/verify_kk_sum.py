"""
Sum over the compactified SPATIAL and TEMPORAL directions of a free scalar:
Kaluza-Klein momenta on the spatial circles plus the Matsubara tower on the
Euclidean time circle, evaluated exactly.

Convention.  Spacetime = R^p x T^n, T^n a product of n circles of
circumference L_1..L_n (one of them may be Euclidean time, L_0 = beta = 1/T).
Free real scalar of mass m, D = p + n.  Modes on T^n carry momenta
2 pi k_a / L_a, k in Z^n.  One-loop effective action

    Gamma = -(1/2) Int_0^inf ds/s Tr exp[-s(-Laplacian + m^2)].

Master formula (derived in results/kk-sum.md, verified here):

    Gamma = -V_p V_n pi^{-D/2} sum_{w in Z^n, w != 0} (m/(2|w.L|))^{D/2} K_{D/2}(m|w.L|)

    m -> 0:  Gamma = -(1/2) V_p V_n pi^{-D/2} Gamma(D/2) sum_{w != 0} |w.L|^{-D}

with V_p the non-compact volume, V_n = prod_a L_a, |w.L|^2 = sum_a w_a^2 L_a^2.

Run:  python3 results/verify_kk_sum.py
"""

import mpmath as mp
from itertools import product

mp.mp.dps = 30
pi = mp.pi
CUT = 200.0
FAIL = []


def head(s):
    print("\n" + "=" * 78)
    print(s)
    print("=" * 78)


def chk(name, val, ref, tol, rel=False):
    err = abs(val - ref)
    if rel:
        err = err / abs(ref)
    ok = err < tol
    if not ok:
        FAIL.append(name)
    print("  " + name)
    print("      computed  " + mp.nstr(val, 24))
    print("      reference " + mp.nstr(ref, 24))
    print("      |diff|    " + mp.nstr(err, 3).rjust(10) + ("   OK" if ok else "   *** FAIL ***"))
    return ok


# =====================================================================
#  Theta(s) = sum_{k in Z^n} exp(-s sum_a (2 pi k_a/L_a)^2)
#  s >= 1: direct sum over the momenta.  s < 1: the dual (winding) form.
#  They are the same function; establishing that is section 1.
# =====================================================================
def theta_direct(Ls, s):
    n = len(Ls)
    out = mp.mpf(0)
    K = [max(1, int(mp.ceil(mp.sqrt(CUT / (s * (2 * pi / Ls[a]) ** 2))))) + 1 for a in range(n)]
    for k in product(*[range(-K[a], K[a] + 1) for a in range(n)]):
        e = s * sum((2 * pi * k[a] / Ls[a]) ** 2 for a in range(n))
        if e < CUT:
            out += mp.e ** (-e)
    return out


def theta_dual(Ls, s):
    n = len(Ls)
    Vn = mp.fprod(Ls)
    out = mp.mpf(0)
    K = [max(1, int(mp.ceil(mp.sqrt(4 * s * CUT) / Ls[a]))) + 1 for a in range(n)]
    for w in product(*[range(-K[a], K[a] + 1) for a in range(n)]):
        e = sum((w[a] * Ls[a]) ** 2 for a in range(n)) / (4 * s)
        if e < CUT:
            out += mp.e ** (-e)
    return Vn / (4 * pi * s) ** (mp.mpf(n) / 2) * out


def theta(Ls, s):
    return theta_direct(Ls, s) if s >= 1 else theta_dual(Ls, s)


def theta_minus_bulk(Ls, s):
    """Theta(s) - V_n (4 pi s)^{-n/2}, computed without cancellation.
       This is the image sum; it is exponentially small as s -> 0."""
    n = len(Ls)
    Vn = mp.fprod(Ls)
    if s >= 1:
        return theta_direct(Ls, s) - Vn / (4 * pi * s) ** (mp.mpf(n) / 2)
    out = mp.mpf(0)
    K = [max(1, int(mp.ceil(mp.sqrt(4 * s * CUT) / Ls[a]))) + 1 for a in range(n)]
    for w in product(*[range(-K[a], K[a] + 1) for a in range(n)]):
        if all(x == 0 for x in w):
            continue
        e = sum((w[a] * Ls[a]) ** 2 for a in range(n)) / (4 * s)
        if e < CUT:
            out += mp.e ** (-e)
    return Vn / (4 * pi * s) ** (mp.mpf(n) / 2) * out


def theta_len(Ls, t):
    """sum_{k in Z^n} exp(-t sum_a (k_a L_a)^2), the 'length' form of the
       theta function, dual to sum_w exp(-(pi^2/t) sum_a w_a^2/L_a^2)."""
    n = len(Ls)
    out = mp.mpf(0)
    K = [max(1, int(mp.ceil(mp.sqrt(CUT / (t * Ls[a] * Ls[a]))))) + 1 for a in range(n)]
    for k in product(*[range(-K[a], K[a] + 1) for a in range(n)]):
        e = t * sum((k[a] * Ls[a]) ** 2 for a in range(n))
        if e < CUT:
            out += mp.e ** (-e)
    return out


# =====================================================================
# 1.  Poisson / Kneser summation on T^n
# =====================================================================
head("1.  KK momentum sum == winding sum (the identity everything rests on)")
for Ls in (["1.3", "0.8"], ["2", "1", "0.5"], ["0.31", "4.7"], ["0.9"],
           ["1.7", "0.4", "2.2"]):
    for ss2 in ("0.05", "0.6", "3.7"):
        Ls2 = [mp.mpf(x) for x in Ls]
        s = mp.mpf(ss2)
        chk("n=%d L=%s s=%s" % (len(Ls2), [mp.nstr(x, 4) for x in Ls2], ss2),
            theta_direct(Ls2, s), theta_dual(Ls2, s), mp.mpf("1e-22"))

# =====================================================================
# 2.  zeta(-1) = -1/12, zeta(-3) = 1/120 from an exponential regulator
#     sum_{n>=1} n^k x^n = sum_{j=1}^{k+1} S(k+1,j) j! x^j/(1-x)^{j+1}
#     => sum n^k e^{-eps n} = k!/eps^{k+1} + zeta(-k) + O(eps^2)
# =====================================================================
def dirichlet_reg(k, eps):
    x = mp.e ** (-eps)
    row = [0] * (k + 1)                         # Stirling numbers S(k,j), 2nd kind
    row[1] = 1
    for nn in range(1, k):
        new = [0] * (k + 1)
        for j in range(1, nn + 2):
            new[j] = row[j - 1] + j * row[j]
        row = new
    S = mp.mpf(0)
    for j in range(1, k + 1):
        S += row[j] * mp.factorial(j) * x ** j / (1 - x) ** (j + 1)
    return S - mp.factorial(k) / eps ** (k + 1)


head("2.  zeta regularisation reproduced from an exponential regulator")
for k, ref in ((1, mp.mpf(-1) / 12), (3, mp.mpf(1) / 120)):
    v1 = dirichlet_reg(k, mp.mpf("3e-3"))
    v2 = dirichlet_reg(k, mp.mpf("3e-4"))
    print("  k=%d: eps=3e-3 -> %s   eps=3e-4 -> %s" % (k, mp.nstr(v1, 22), mp.nstr(v2, 22)))
    chk("zeta(-%d) after the pole %d!/eps^{%d} is subtracted" % (k, k, k + 1),
        v2, ref, mp.mpf("1e-8"))

# =====================================================================
# 3.  proper-time integral -> Bessel K, and its m -> 0 limit
# =====================================================================
head("3.  int_0^inf s^{-1-D/2} e^{-m^2 s-c/(4s)} ds = 2 (2m/sqrt c)^{D/2} K_{D/2}(m sqrt c)")
for D, m, c in ((2, "1", "4"), (4, "0.7", "2.5"), (6, "1.3", "0.9"), (4, "3", "0.04")):
    Dd = mp.mpf(D); mm = mp.mpf(m); cc = mp.mpf(c)
    I = mp.quad(lambda s: s ** (-1 - Dd / 2) * mp.e ** (-mm * mm * s - cc / (4 * s)), [0, mp.inf])
    ref = 2 * (2 * mm / mp.sqrt(cc)) ** (Dd / 2) * mp.besselk(Dd / 2, mm * mp.sqrt(cc))
    chk("D=%d m=%s |w.L|=%s" % (D, m, mp.nstr(mp.sqrt(cc), 3)), I, ref, mp.mpf("1e-22"))

head("3b. m -> 0 limit:  2^D Gamma(D/2) |w.L|^{-D}  (the m->0 reading of (3))")
for D, c in ((2, "4"), (4, "2.5"), (6, "0.9")):
    Dd = mp.mpf(D); cc = mp.mpf(c); mm = mp.mpf("1e-9")
    I = mp.quad(lambda s: s ** (-1 - Dd / 2) * mp.e ** (-mm * mm * s - cc / (4 * s)), [0, mp.inf])
    ref = 2 ** Dd * mp.gamma(Dd / 2) * cc ** (-Dd / 2)
    chk("D=%d" % D, I, ref, mp.mpf("1e-15"), rel=True)

# =====================================================================
#  The sigma-quadrature: Gamma/V_p as one convergent integral, with the
#  non-compact (bulk) vacuum energy subtracted.  Uses no Bessel, no
#  lattice sum and no Bose-gas formula: an independent code path.
#    Gamma/V_p = -(1/2) Int_0^inf ds/s (4 pi s)^{-p/2} e^{-m^2 s}
#                       [Theta(s) - V_n (4 pi s)^{-n/2}]
# =====================================================================
def gamma_over_Vp_quad(Ls, m, p, split=1.0):
    Ls = [mp.mpf(x) for x in Ls]
    m = mp.mpf(m)
    pp = mp.mpf(p)

    def f(s):
        return (-mp.mpf(1) / 2) * s ** -1 * (4 * pi * s) ** (-pp / 2) * mp.e ** (-m * m * s) \
            * theta_minus_bulk(Ls, s)

    return mp.quad(f, [0, split]) + mp.quad(f, [split, mp.inf])


head("4a. (p,n)=(1,1) m=0: one compact boson, E = -pi/(6L)  [c=1, periodic]")
L = mp.mpf("0.7")
E1 = -(mp.mpf(1) / 2) * L * pi ** (-1) * mp.gamma(1) * (2 * mp.zeta(2) / L ** 2)
chk("master formula, sum_k' |kL|^{-2} = 2 zeta(2)/L^2", E1, -pi / (6 * L), mp.mpf("1e-25"))
chk("sigma-quadrature (bulk subtracted)", gamma_over_Vp_quad([L], 0, 1), -pi / (6 * L),
    mp.mpf("1e-16"), rel=True)


def E2_reg(delta):
    """regulated mode sum with its cutoff pole removed by hand"""
    x = mp.e ** (-delta * 2 * pi / L)
    return (2 * pi / L) * x / (1 - x) ** 2 - L / (2 * pi * delta ** 2)


print("  zeta-free route, regulated mode sum minus its pole L/(2 pi d^2):")
for d in ("1e-2", "1e-3", "1e-4"):
    print("      d=%s: %s" % (d, mp.nstr(E2_reg(mp.mpf(d)), 22)))
chk("regulated mode sum - L/(2 pi delta^2), delta=1e-4", E2_reg(mp.mpf("1e-4")),
    -pi / (6 * L), mp.mpf("1e-6"))

head("4b. (p,n)=(2,1) m>0, D=3: massive Bessel lattice vs sigma-quadrature")
print("  Gamma/V_2 = -L pi^{-3/2} sum_{w!=0} (m/(2|w|L))^{3/2} K_{3/2}(m|w|L)")
for ms in ("0.25", "1", "2.5", "6"):
    m = mp.mpf(ms)
    wmax = int(mp.ceil(60 / (m * L))) + 2
    bess = -L * pi ** (mp.mpf(-3) / 2) * 2 * mp.fsum(
        [(m / (2 * w * L)) ** (mp.mpf(3) / 2) * mp.besselk(mp.mpf(3) / 2, m * w * L)
         for w in range(1, wmax + 1)])
    quad = gamma_over_Vp_quad([L], m, 2)
    chk("m=%s: Bessel lattice vs sigma-quad" % ms, bess, quad, mp.mpf("1e-16"), rel=True)
zz = mp.mpf("1.7")
chk("K_{3/2}(z) elementary form at z=1.7",
    mp.besselk(mp.mpf(3) / 2, zz), mp.sqrt(pi / (2 * zz)) * mp.e ** (-zz) * (1 + 1 / zz),
    mp.mpf("1e-25"))

head("5.  (p,n)=(3,1) m=0, D=4: energy per unit area = -pi^2/(90 L^3)")
L = mp.mpf("1.4")
E_A = -(mp.mpf(1) / 2) * L * pi ** (-2) * mp.gamma(2) * (2 * mp.zeta(4) / L ** 4)
chk("master formula", E_A, -pi ** 2 / (90 * L ** 3), mp.mpf("1e-25"))
chk("sigma-quadrature (bulk subtracted)", gamma_over_Vp_quad([L], 0, 3),
    -pi ** 2 / (90 * L ** 3), mp.mpf("1e-16"), rel=True)
# dim reg: Int d^d k/(2 pi)^d (k^2+M^2)^{1/2}
#          = (4 pi)^{-d/2} Gamma(-1/2-d/2)/Gamma(-1/2) M^{d+1},  d = 2 here
D1 = mp.mpf(2)
Gam = (4 * pi) ** (-D1 / 2) * mp.gamma(-mp.mpf(1) / 2 - D1 / 2) / mp.gamma(-mp.mpf(1) / 2)
E_A2 = (mp.mpf(1) / 2) * Gam * (2 * pi / L) ** 3 * 2 * (mp.mpf(1) / 120)
chk("dim-reg of the 2 transverse momenta + zeta(-3)=1/120 in the KK tower",
    E_A2, -pi ** 2 / (90 * L ** 3), mp.mpf("1e-22"))

# =====================================================================
# 6.  the two-circle lattice sum:  G_s = sum'_{Z^2} (k0^2 b^2 + k1^2 L^2)^{-s}
# =====================================================================
def G_theta(beta, L, s=2, cut=50.0):
    """theta-split at t = 1; uses gammainc for the t < 1 piece"""
    beta = mp.mpf(beta); L = mp.mpf(L); s = mp.mpf(s)
    tot = pi / (beta * L) / (s - 1) - mp.mpf(1) / s
    n0 = int(mp.ceil(mp.sqrt(cut) * beta / pi)) + 1
    n1 = int(mp.ceil(mp.sqrt(cut) * L / pi)) + 1
    for m0 in range(-n0, n0 + 1):
        for m1 in range(-n1, n1 + 1):
            c = pi ** 2 * (mp.mpf(m0) ** 2 / beta ** 2 + mp.mpf(m1) ** 2 / L ** 2)
            if c == 0 or c >= cut:
                continue
            tot += pi / (beta * L) * c ** (s - 1) * mp.gammainc(1 - s, c, mp.inf)
    tot += mp.quad(lambda t: t ** (s - 1) * (theta_len([beta, L], t) - 1), [1, mp.inf])
    return tot / mp.gamma(s)


def G_2_1d(beta, L, K=400):
    """the same G_2, summed over k0 first (exact Mittag-Leffler sum, exact tail)"""
    beta = mp.mpf(beta); L = mp.mpf(L)
    tot = 2 * mp.zeta(4) / beta ** 4

    def S2(M):
        # sum_{k in Z} (k^2 beta^2 + M^2)^{-2};  A = M/beta
        A = M / beta
        return (pi / (2 * beta ** 4 * A ** 3)) * mp.coth(pi * A) \
            + (pi ** 2 / (2 * beta ** 4 * A ** 2)) / mp.sinh(pi * A) ** 2

    for k1 in range(1, K + 1):
        tot += 2 * S2(mp.mpf(k1) * L)
    tail = (pi * beta ** 3 / (2 * L ** 3)) * (mp.zeta(3) - mp.fsum(
        [mp.mpf(k) ** -3 for k in range(1, K + 1)]))
    return tot + 2 * tail / beta ** 4


head("6.  two-circle lattice sum  G(beta,L) = sum' (k0^2 beta^2 + k1^2 L^2)^{-2}")
chk("beta=L=1 must equal 4 zeta(2) * Catalan", G_theta(1, 1),
    4 * mp.zeta(2) * mp.mpf("0.915965594177219015054603514932384110774"), mp.mpf("1e-20"))
for (b, l) in (("1.3", "0.9"), ("2", "5"), ("0.5", "0.35")):
    chk("theta-split vs k0-summed, beta=%s L=%s" % (b, l),
        G_theta(mp.mpf(b), mp.mpf(l)), G_2_1d(mp.mpf(b), mp.mpf(l)), mp.mpf("1e-17"))

# =====================================================================
# 7.  finite T with one compact direction: F/A = -(L/(2 pi^2)) G(beta,L)
# =====================================================================
def F_lat(beta, L):
    return -(mp.mpf(L) / (2 * pi ** 2)) * G_2_1d(mp.mpf(beta), mp.mpf(L))


def F_quad(beta, L):
    """(p,n)=(2,2): Gamma/V_2 with V_2 = beta * A, divided by beta"""
    return gamma_over_Vp_quad([mp.mpf(beta), mp.mpf(L)], 0, 2) / mp.mpf(beta)


def F_bose(beta, L):
    """E_cas + T sum_n int d^2k/(2 pi)^2 log(1 - e^{-beta sqrt(k^2+M_n^2)})"""
    beta = mp.mpf(beta); L = mp.mpf(L); T = 1 / beta
    nmax = int(mp.ceil(4 + 70 * beta / (2 * pi * L)))
    tot = mp.mpf(0)
    for n in range(-nmax, nmax + 1):
        Mk = 2 * pi * abs(n) / L
        kmax = Mk + 70 / beta
        pts = sorted(set(p for p in ([0, Mk, 2 * Mk, Mk + 5 / beta, kmax] if Mk > 0
                                     else [0, 5 / beta, kmax]) if p <= kmax))
        tot += mp.quad(lambda p: p * mp.log1p(-mp.e ** (-beta * mp.sqrt(p * p + Mk * Mk))), pts)
    return -pi ** 2 / (90 * L ** 3) + T * tot / (2 * pi)


head("7.  finite T, one compact circle: lattice vs sigma-quad vs E_cas + Bose gas")
for (b, l) in (("1.1", "0.7"), ("2.5", "1.3"), ("0.4", "0.5")):
    beta = mp.mpf(b); L = mp.mpf(l)
    Fl = F_lat(beta, L)
    Fq = F_quad(beta, L)
    print("  beta=%s L=%s:  lattice %s   sigma-quad %s" % (b, l, mp.nstr(Fl, 22), mp.nstr(Fq, 22)))
    chk("  lattice vs sigma-quad, beta=%s L=%s" % (b, l), Fl, Fq, mp.mpf("1e-16"), rel=True)
    if (b, l) == ("1.1", "0.7"):
        Fb = F_bose(beta, L)
        print("      E_cas + Bose gas %s" % mp.nstr(Fb, 22))
        chk("  vs E_cas + Bose gas (the 'Casimir + thermal excitations' split)",
            Fl, Fb, mp.mpf("1e-13"), rel=True)

# =====================================================================
# 8.  limits
# =====================================================================
head("8a. beta -> infinity at fixed L  =>  Casimir value -pi^2/(90 L^3)")
L = mp.mpf(1)
for b in ("8", "20", "50"):
    bb = mp.mpf(b)
    print("  beta=%3s:  F/A = %s   Casimir + zeta(3)/(2 pi beta^3) = %s"
          % (b, mp.nstr(F_lat(bb, L), 24),
             mp.nstr(-pi ** 2 / (90 * L ** 3) - mp.zeta(3) / (2 * pi * bb ** 3), 24)))
chk("beta=50, L=1 vs Casimir + the leading thermal correction",
    F_lat(mp.mpf(50), L), -pi ** 2 / (90 * L ** 3) - mp.zeta(3) / (2 * pi * 50 ** 3),
    mp.mpf("1e-11"), rel=True)
chk("the same at beta=8", F_lat(mp.mpf(8), L),
    -pi ** 2 / (90 * L ** 3) - mp.zeta(3) / (2 * pi * 8 ** 3), mp.mpf("1e-7"), rel=True)

head("8b. beta >> L  =>  (2+1)-dim:  F/A = -pi^2/(90L^3) - zeta(3)/(2 pi beta^3)")
L = mp.mpf("0.5")
for b in ("6", "12", "25"):
    b = mp.mpf(b)
    pred = -pi ** 2 / (90 * L ** 3) - mp.zeta(3) / (2 * pi * b ** 3)
    print("  beta=%4s:  F/A = %s   two-term %s"
          % (mp.nstr(b, 3), mp.nstr(F_lat(b, L), 24), mp.nstr(pred, 24)))
chk("beta=25, L=0.5 vs the two-term asymptotic", F_lat(mp.mpf(25), L),
    -pi ** 2 / (90 * L ** 3) - mp.zeta(3) / (2 * pi * 25 ** 3), mp.mpf("1e-16"))

head("8c. L -> infinity at fixed T  =>  4d Stefan-Boltzmann, F/(A L) = -pi^2 T^4/90")
beta = mp.mpf("1")
for l in ("10", "20", "40"):
    l = mp.mpf(l)
    val = F_lat(beta, l) / l
    print("  L=%4s:  F/(A L) = %s   -pi^2/90 = %s   rel.dev %s"
          % (mp.nstr(l, 3), mp.nstr(val, 24), mp.nstr(-pi ** 2 / 90, 24),
             mp.nstr(val / (-pi ** 2 / 90) - 1, 3)))

head("8d. L >> beta  =>  4d SB + the leading winding correction")
beta = mp.mpf("1")
for l in ("8", "16", "32"):
    l = mp.mpf(l)
    pred = -pi ** 2 * l / (90 * beta ** 4) - mp.zeta(3) / (2 * pi * l ** 2 * beta)
    print("  L=%3s:  F/A = %s   prediction %s   diff %s"
          % (l, mp.nstr(F_lat(beta, l), 24), mp.nstr(pred, 24), mp.nstr(F_lat(beta, l) - pred, 3)))

head("8e. thermal <-> spatial circle symmetry:  beta F(beta,L) = L F(L,beta)")
for (b, l) in (("0.8", "2.3"), ("0.35", "4.1")):
    b = mp.mpf(b); l = mp.mpf(l)
    chk("beta=%s L=%s" % (mp.nstr(b, 3), mp.nstr(l, 3)),
        b * F_lat(b, l), l * F_lat(l, b), mp.mpf("1e-19"))

# =====================================================================
# 9.  (p,n) = (4,2), D = 6, two equal circles:  Gamma/V_4 = -zeta(3)/(8 L^4)
# =====================================================================
head("9.  (p,n)=(4,2), D=6, L1=L2=L:  Gamma/V_4 = -zeta(3)/(8 L^4)")
L = mp.mpf("0.9")
G3 = G_theta(1, 1, s=3)
print("  theta-split G_3(1,1) = %s" % mp.nstr(G3, 24))
chk("G_3(1,1) = 4 zeta(3) beta(3) = pi^3 zeta(3)/8", G3, pi ** 3 * mp.zeta(3) / 8, mp.mpf("1e-19"))
val = -(mp.mpf(1) / 2) * L ** 2 * pi ** (-3) * mp.gamma(3) * (G3 / L ** 6)
chk("master formula: V_n = L^2, sum'|w.L|^{-6} = G_3/L^6", val, -mp.zeta(3) / (8 * L ** 4),
    mp.mpf("1e-19"))
chk("sigma-quadrature (independent code path)", gamma_over_Vp_quad([L, L], 0, 4),
    -mp.zeta(3) / (8 * L ** 4), mp.mpf("1e-15"), rel=True)

print("\n" + "=" * 78)
print("FAILURES: " + (str(FAIL) if FAIL else "none"))
print("=" * 78)
