#!/usr/bin/env python3
"""
kk_classical.py -- exact symbolic/jet certificates for the classical Kaluza-Klein reduction.

All arithmetic is exact (fractions.Fraction).  The Ricci scalar of a metric whose
components are truncated Taylor polynomials of total degree <= 2 in the base
coordinates is evaluated at the origin.  A metric identity that is polynomial
(rational) of degree <= 2 in the 2-jets is thereby verified at a generic point;
random rational jets give a Schwartz-Zippel certificate: a nonzero difference
would vanish at a random point of a set of size S with probability <= 2/S.
We use several independent seeds.

Checks
  1. Ricci scalar decomposition on M_d x T^n, n = 1 and n = 2, internal signature eps = +1 (spacelike) and -1 (timelike):
       n=1:  Rhat = R[g] - 2 Box sigma - 2 (d sigma)^2 - (eps/4) e^{2 sigma} F^2
       n=2:  Rhat = R[g] - 4 Box sigma - 6 (d sigma)^2 - (1/4) Tr(gbar^{-1} d gbar)^2
                     - (eps/4) e^{2 sigma} gbar_{ab} F^a_{mn} F^{b mn}
     with gamma_{ab} = e^{2 sigma} gbar_{ab}, det gbar = 1.
  2. Weyl identity  R[e^{2w} gt] = e^{-2w}[R[gt] - 2(d-1) Box_t w - (d-1)(d-2)(d_t w)^2]  for d = 2,3.
  3. The integrated/reduced action coefficients and the Einstein-frame exponents.
"""
from fractions import Fraction
import random, sys

# ------------------------- truncated polynomial arithmetic -------------------------
class Poly:
    __slots__ = ('d', 'c')
    def __init__(self, d, c=None):
        self.d = d
        self.c = c if c is not None else {}
    @staticmethod
    def const(d, v):
        v = Fraction(v)
        return Poly(d, {} if v == 0 else {(0,)*d: v})
    @staticmethod
    def var(d, i):
        e = [0]*d; e[i] = 1
        return Poly(d, {tuple(e): Fraction(1)})
    def __add__(self, o):
        if not isinstance(o, Poly): o = Poly.const(self.d, o)
        r = dict(self.c)
        for k, v in o.c.items():
            r[k] = r.get(k, Fraction(0)) + v
            if r[k] == 0: del r[k]
        return Poly(self.d, r)
    __radd__ = __add__
    def __neg__(self):
        return Poly(self.d, {k: -v for k, v in self.c.items()})
    def __sub__(self, o):
        if not isinstance(o, Poly): o = Poly.const(self.d, o)
        return self + (-o)
    def __rsub__(self, o):
        return Poly.const(self.d, o) - self
    def __mul__(self, o):
        if not isinstance(o, Poly): o = Poly.const(self.d, o)
        r = {}
        for k1, v1 in self.c.items():
            for k2, v2 in o.c.items():
                k = tuple(a+b for a, b in zip(k1, k2))
                if sum(k) <= 2:
                    r[k] = r.get(k, Fraction(0)) + v1*v2
        return Poly(self.d, {k: v for k, v in r.items() if v != 0})
    __rmul__ = __mul__
    def __truediv__(self, c):
        c = Fraction(c)
        return Poly(self.d, {k: v/c for k, v in self.c.items()})
    def diff(self, i):
        r = {}
        for k, v in self.c.items():
            if k[i] > 0:
                kk = list(k); kk[i] -= 1; kk = tuple(kk)
                r[kk] = r.get(kk, Fraction(0)) + v*k[i]
        return Poly(self.d, {k: v for k, v in r.items() if v != 0})
    def at0(self):
        return self.c.get((0,)*self.d, Fraction(0))

def exp_trunc(p):
    assert p.at0() == 0
    one = Poly.const(p.d, 1)
    return one + p + (p*p)/2

def mat_inv0(M):
    n = len(M)
    A = [[Fraction(M[i][j]) for j in range(n)] + [Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]
    for col in range(n):
        piv = next(r for r in range(col, n) if A[r][col] != 0)
        A[col], A[piv] = A[piv], A[col]
        pv = A[col][col]
        A[col] = [x/pv for x in A[col]]
        for r in range(n):
            if r != col and A[r][col] != 0:
                f = A[r][col]
                A[r] = [x - f*y for x, y in zip(A[r], A[col])]
    return [[A[i][n+j] for j in range(n)] for i in range(n)]

def sum_poly(terms, d):
    r = Poly.const(d, 0)
    for t in terms: r = r + t
    return r

def ricci_scalar(G, d):
    """G: N x N matrix of Poly in d base variables; internal indices >= d have no
    coordinate dependence.  Returns R(0) as a Fraction (Euclidean-signature algebra)."""
    N = len(G)
    G0 = [[G[i][j].at0() for j in range(N)] for i in range(N)]
    Ginv0 = mat_inv0(G0)
    dG = [[G[i][j] - Poly.const(d, G0[i][j]) for j in range(N)] for i in range(N)]
    def mm(A, B):
        return [[sum_poly([A[i][t]*B[t][j] for t in range(len(B))], d) for j in range(len(B[0]))] for i in range(len(A))]
    C0 = [[Poly.const(d, Ginv0[i][j]) for j in range(N)] for i in range(N)]
    T1 = mm(mm(C0, dG), C0)
    T2 = mm(mm(mm(mm(C0, dG), C0), dG), C0)
    Ginv = [[C0[i][j] - T1[i][j] + T2[i][j] for j in range(N)] for i in range(N)]
    Gamma = [[[Poly.const(d, 0) for _ in range(N)] for _ in range(N)] for _ in range(N)]
    for a in range(N):
        for b in range(N):
            for c in range(N):
                s = Poly.const(d, 0)
                for e in range(N):
                    term = Poly.const(d, 0)
                    if c < d: term = term + G[e][b].diff(c)
                    if b < d: term = term + G[e][c].diff(b)
                    if e < d: term = term - G[b][c].diff(e)
                    s = s + Ginv[a][e]*term
                Gamma[a][b][c] = s/2
    Ric = [[Poly.const(d, 0) for _ in range(N)] for _ in range(N)]
    for b in range(N):
        for dd in range(N):
            val = Poly.const(d, 0)
            for a in range(N):
                if a < d:
                    val = val + Gamma[a][b][dd].diff(a)
                if dd < d:
                    val = val - Gamma[a][a][b].diff(dd)
                for e in range(N):
                    val = val + Gamma[a][a][e]*Gamma[e][b][dd] - Gamma[a][dd][e]*Gamma[e][b][a]
            Ric[b][dd] = val
    R = Poly.const(d, 0)
    for b in range(N):
        for dd in range(N):
            R = R + Ginv[b][dd]*Ric[b][dd]
    return R.at0()

def rand_frac(rng, lo=-4, hi=4):
    return Fraction(rng.randint(lo, hi), rng.choice([1, 1, 1, 2, 3]))

# ------------------------- metric jets -------------------------
def base_metric(d, rng):
    g = [[Poly.const(d, 1 if m == n else 0) for n in range(d)] for m in range(d)]
    for m in range(d):
        for n in range(m, d):
            for a in range(d):
                for b in range(a, d):
                    cf = rand_frac(rng)
                    term = Poly.var(d, a)*Poly.var(d, b)*Fraction(1, 2)*cf
                    g[m][n] = g[m][n] + term
                    if m != n: g[n][m] = g[n][m] + term
    return g

def sigma_A(d, rng):
    sig = Poly.const(d, 0)
    for a in range(d):
        sig = sig + Poly.var(d, a)*rand_frac(rng)
        for b in range(d):
            sig = sig + Poly.var(d, a)*Poly.var(d, b)*Fraction(1, 2)*rand_frac(rng)
    A = []
    for m in range(d):
        val = Poly.const(d, 0)
        for a in range(d):
            val = val + Poly.var(d, a)*rand_frac(rng)
            for b in range(d):
                val = val + Poly.var(d, a)*Poly.var(d, b)*Fraction(1, 2)*rand_frac(rng)
        A.append(val)
    return sig, A

def check_n1(d, eps, seed):
    rng = random.Random(seed)
    g = base_metric(d, rng)
    sig, A = sigma_A(d, rng)
    e2s = exp_trunc(sig*2)
    N = d + 1
    G = [[Poly.const(d, 0) for _ in range(N)] for _ in range(N)]
    for m in range(d):
        for n in range(d):
            G[m][n] = g[m][n] + e2s*A[m]*A[n]*eps
        G[m][d] = e2s*A[m]*eps
        G[d][m] = G[m][d]
    G[d][d] = e2s*eps
    Rhat = ricci_scalar(G, d)
    Rbase = ricci_scalar(g, d)
    box = sum(sig.diff(a).diff(a).at0() for a in range(d))
    grad2 = sum(sig.diff(a).at0()**2 for a in range(d))
    F = [[A[n].diff(m).at0() - A[m].diff(n).at0() for n in range(d)] for m in range(d)]
    F2 = sum(F[m][n]**2 for m in range(d) for n in range(d))
    # e^{2 sigma}(0)=1
    residual = Rhat - (Rbase - 2*box - 2*grad2 - eps*Fraction(1, 4)*F2)
    return residual

def check_n2(d, eps, seed):
    rng = random.Random(seed)
    g = base_metric(d, rng)
    sig, _ = sigma_A(d, rng)
    # unimodular 2x2 metric gbar = [[1+da, bb],[bb, (1+bb^2)/(1+da)]]
    def jet0():
        p = Poly.const(d, 0)
        for a in range(d):
            p = p + Poly.var(d, a)*rand_frac(rng)
            for b in range(d):
                p = p + Poly.var(d, a)*Poly.var(d, b)*Fraction(1, 2)*rand_frac(rng)
        return p
    da = jet0(); bb = jet0()
    ainv = Poly.const(d, 1) - da + da*da
    c22 = (Poly.const(d, 1) + bb*bb)*ainv
    gbar = [[Poly.const(d, 1) + da, bb], [bb, c22]]
    e2s = exp_trunc(sig*2)
    # A^a_mu, a = 0,1 (internal), mu = 0..d-1
    A = [[jet0() for _ in range(d)] for _ in range(2)]
    N = d + 2
    G = [[Poly.const(d, 0) for _ in range(N)] for _ in range(N)]
    for m in range(d):
        for n in range(d):
            G[m][n] = g[m][n]
            for a in range(2):
                for b in range(2):
                    G[m][n] = G[m][n] + eps*e2s*gbar[a][b]*A[a][m]*A[b][n]
        for a in range(2):
            val = Poly.const(d, 0)
            for b in range(2):
                val = val + eps*e2s*gbar[b][a]*A[b][m]
            G[m][d + a] = val
            G[d + a][m] = val
    for a in range(2):
        for b in range(2):
            G[d + a][d + b] = eps*e2s*gbar[a][b]
    Rhat = ricci_scalar(G, d)
    Rbase = ricci_scalar(g, d)
    box = sum(sig.diff(a).diff(a).at0() for a in range(d))
    grad2 = sum(sig.diff(a).at0()**2 for a in range(d))
    def dmat(M, mu):
        return [[M[i][j].diff(mu).at0() for j in range(2)] for i in range(2)]
    T = Fraction(0)
    for mu in range(d):
        dg = dmat(gbar, mu)
        T += sum(dg[i][j]*dg[j][i] for i in range(2) for j in range(2))
    F = [[[[A[a][n].diff(m).at0() - A[a][m].diff(n).at0() for n in range(d)] for m in range(d)] for a in range(2)]][0]
    Gterm = Fraction(0)
    for a in range(2):
        for b in range(2):
            val = Fraction(0)
            for m in range(d):
                for n in range(d):
                    val += F[a][m][n]*F[b][m][n]
            Gterm += gbar[a][b].at0()*val
    residual = Rhat - (Rbase - 4*box - 6*grad2 - Fraction(1, 4)*T - eps*Fraction(1, 4)*Gterm)
    return residual


def check_n3(d, eps, seed):
    """n=3 unimodular moduli parametrised by gbar = L D L^T, D=diag(1+D1,1+D2,1/((1+D1)(1+D2)))."""
    rng = random.Random(seed)
    g = base_metric(d, rng)
    sig, _ = sigma_A(d, rng)
    def jet0():
        p = Poly.const(d, 0)
        for a in range(d):
            p = p + Poly.var(d, a)*rand_frac(rng)
            for b in range(d):
                p = p + Poly.var(d, a)*Poly.var(d, b)*Fraction(1, 2)*rand_frac(rng)
        return p
    l21, l31, l32 = jet0(), jet0(), jet0()
    D1, D2 = jet0(), jet0()
    d3 = (Poly.const(d,1) - D1 + D1*D1)*(Poly.const(d,1) - D2 + D2*D2)
    D = [Poly.const(d,1)+D1, Poly.const(d,1)+D2, d3]
    L = [[Poly.const(d, 1 if i == j else 0) for j in range(3)] for i in range(3)]
    L[1][0] = l21; L[2][0] = l31; L[2][1] = l32
    gbar = [[Poly.const(d,0) for _ in range(3)] for _ in range(3)]
    for i in range(3):
        for j in range(3):
            val = Poly.const(d,0)
            for a in range(3):
                val = val + L[i][a]*D[a]*L[j][a]
            gbar[i][j] = val
    e2s = exp_trunc(sig*2)
    A = [[jet0() for _ in range(d)] for _ in range(3)]
    N = d + 3
    G = [[Poly.const(d, 0) for _ in range(N)] for _ in range(N)]
    for m in range(d):
        for n in range(d):
            G[m][n] = g[m][n]
            for a in range(3):
                for b in range(3):
                    G[m][n] = G[m][n] + eps*e2s*gbar[a][b]*A[a][m]*A[b][n]
        for a in range(3):
            val = Poly.const(d, 0)
            for b in range(3):
                val = val + eps*e2s*gbar[b][a]*A[b][m]
            G[m][d+a] = val; G[d+a][m] = val
    for a in range(3):
        for b in range(3):
            G[d+a][d+b] = eps*e2s*gbar[a][b]
    Rhat = ricci_scalar(G, d)
    Rbase = ricci_scalar(g, d)
    box = sum(sig.diff(a).diff(a).at0() for a in range(d))
    grad2 = sum(sig.diff(a).at0()**2 for a in range(d))
    def dmat(M, mu):
        return [[M[i][j].diff(mu).at0() for j in range(3)] for i in range(3)]
    Tr = Fraction(0)
    for mu in range(d):
        dg = dmat(gbar, mu)
        Tr += sum(dg[i][j]*dg[j][i] for i in range(3) for j in range(3))
    F = [[[[A[a][n].diff(m).at0() - A[a][m].diff(n).at0() for n in range(d)] for m in range(d)] for a in range(3)]][0]
    Gterm = Fraction(0)
    for a in range(3):
        for b in range(3):
            val = Fraction(0)
            for m in range(d):
                for n in range(d):
                    val += F[a][m][n]*F[b][m][n]
            Gterm += gbar[a][b].at0()*val
    return Rhat - (Rbase - 6*box - 12*grad2 - Fraction(1,4)*Tr - eps*Fraction(1,4)*Gterm)

def check_weyl(d, seed):
    """g = e^{2w} gt with gt(0)=delta, d gt(0)=0; verify
       R[g] = e^{-2w}[ R[gt] - 2(d-1) Box_t w - (d-1)(d-2)(d_t w)^2 ] at 0."""
    rng = random.Random(seed)
    gt = base_metric(d, rng)
    w = Poly.const(d, 0)
    for a in range(d):
        w = w + Poly.var(d, a)*rand_frac(rng)
        for b in range(d):
            w = w + Poly.var(d, a)*Poly.var(d, b)*Fraction(1, 2)*rand_frac(rng)
    e2w = exp_trunc(w*2)
    g = [[e2w*gt[i][j] for j in range(d)] for i in range(d)]
    Rg = ricci_scalar(g, d)
    Rgt = ricci_scalar(gt, d)   # gt(0)=delta, d gt(0)=0
    box = sum(w.diff(a).diff(a).at0() for a in range(d))
    grad2 = sum(w.diff(a).at0()**2 for a in range(d))
    rhs = Rgt - 2*(d-1)*box - (d-1)*(d-2)*grad2   # e^{-2w(0)}=1
    return Rg - rhs

def main():
    print("="*78)
    print("KK classical reduction: exact jet certificates (arithmetic in Q)")
    print("="*78)
    ok = True
    print("\n[1] n=1 Ricci scalar identity  Rhat = R - 2 Box s - 2 (ds)^2 - (eps/4) F^2")
    for d in (2, 3, 4):
        for eps in (1, -1):
            res = [check_n1(d, eps, seed=1234 + 17*d + eps*100 + s) for s in range(3)]
            good = all(r == 0 for r in res)
            ok &= good
            print(f"    d={d} eps={eps:+d}: residuals {res}  -> {'ZERO (exact)' if good else 'FAIL'}")
    print("\n[2] n=2 Ricci scalar identity  Rhat = R - 4 Box s - 6 (ds)^2 - (1/4)Tr(gbar^-1 d gbar)^2 - (eps/4) gbar_ab F^a F^b")
    for d in (2, 4):
        for eps in (1, -1):
            res = [check_n2(d, eps, seed=777 + 13*d + eps*50 + s) for s in range(3)]
            good = all(r == 0 for r in res)
            ok &= good
            print(f"    d={d} eps={eps:+d}: residuals {res}  -> {'ZERO (exact)' if good else 'FAIL'}")
    print("\n[2b] n=3 Ricci scalar identity  Rhat = R - 6 Box s - 12 (ds)^2 - (1/4)Tr(gbar^-1 d gbar)^2 - (eps/4) gbar_ab F^a F^b")
    for d in (2, 3):
        for eps in (1, -1):
            res = [check_n3(d, eps, seed=900 + 11*d + eps*40 + s) for s in range(3)]
            good = all(r == 0 for r in res)
            ok &= good
            print(f"    d={d} eps={eps:+d}: residuals {res}  -> {'ZERO (exact)' if good else 'FAIL'}")
    print("\n[3] Weyl identity  R[e^{2w} gt] = e^{-2w}[R[gt] - 2(d-1)Box w - (d-1)(d-2)(dw)^2]")
    for d in (2, 3, 4):
        res = [check_weyl(d, seed=31 + d*7 + s) for s in range(3)]
        good = all(r == 0 for r in res)
        ok &= good
        print(f"    d={d}: residuals {res}  -> {'ZERO (exact)' if good else 'FAIL'}")
    print("\n[4] Reduced action / Einstein-frame coefficients (exact algebra)")
    # Jordan action: e^{phi}[R + (n-1)/n (dphi)^2 - 1/4 Tr(gbar^-1 dgbar)^2 - 1/4 e^{2phi/n} gbar_ab F^a F^b]
    # Einstein frame: g = e^{-2 phi/(d-2)} gt
    # dilaton kinetic coefficient:  -[ (d-1)/(d-2) - (n-1)/n ] = -(D-2)/(n(d-2))
    # gauge exponent: 2 phi (1/n + 1/(d-2)) = 2(D-2)/(n(d-2)) phi = a * phi_c
    # canonical dilaton: phi_c = sqrt(2(D-2)/(n(d-2))) phi,  a = sqrt(2(D-2)/(n(d-2)))
    for (d, n) in [(4, 1), (4, 2), (4, 6), (5, 1), (3, 1)]:
        D = d + n
        kin = Fraction(D - 2, n*(d - 2))
        a2 = Fraction(2*(D - 2), n*(d - 2))
        print(f"    d={d}, n={n}, D={D}: dilaton kinetic coeff = -{kin}(dphi)^2,  a^2 = {a2},  a = sqrt({a2})")
    print("\nALL EXACT CHECKS PASSED" if ok else "\nSOME CHECKS FAILED")
    return 0 if ok else 1

if __name__ == "__main__":
    sys.exit(main())
