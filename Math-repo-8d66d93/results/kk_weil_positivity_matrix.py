#!/usr/bin/env python3
"""
Finite-dimensional Weil positivity certificate in the even Legendre basis.

For L>0 and f even real supported in [-L,L], let g=f*f (f even),
F(t)=int_{-L}^L f(x)e^{itx} dx.  The zero-free (prime-only) formula is

 Q(f) = sum_rho F((rho-1/2)/i)^2
      = 2 F(i/2)^2 - (gamma+log pi+log(1-e^{-4L})) g(0)
        + int_0^{2L} 2(e^{-2x}g(0)-e^{-x/2}g(x))/(1-e^{-2x}) dx
        - 2 sum_{2<=n, log n<2L} Lambda(n)/sqrt(n) g(log n).

We compute the matrix of Q in the orthonormal basis
    f_m(x) = sqrt((4m+1)/(2L)) P_{2m}(x/L),  m=0,...,N-1,
for N=16 and L=0.5, 0.8, and diagonalize it.  All integrals are evaluated
in 50-digit arithmetic; the convolution polynomials are exact (sympy).

Run: python3 weil_positivity_matrix.py
"""
import time
import sympy as sp
import mpmath as mp

mp.mp.dps = 50
N = 16

def make_convolution_polynomials(N):
    """g_{mn}(X) up to the constant c_m c_n L, X=x/L in [0,2]."""
    u, X = sp.symbols('u X')
    degs = [2*m for m in range(N)]
    polys = {}
    for i in range(N):
        d1 = degs[i]
        P1 = sp.legendre(d1, u)
        for j in range(i, N):
            d2 = degs[j]
            P2 = sp.legendre(d2, X - u)
            expr = sp.expand(sp.integrate(P1*P2, (u, X - 1, 1)))
            polys[(i, j)] = sp.lambdify(X, expr, modules='mpmath')
    return polys

def build_matrix(Lval, N, polys, dps=50):
    mp.mp.dps = dps
    L = mp.mpf(str(Lval))
    degs = [2*m for m in range(N)]
    norms = [mp.sqrt(mp.mpf(2*d + 1)/(2*L)) for d in degs]
    # F_m(i/2) = norm_m * L * int_{-1}^1 P_d(u) exp(-L u/2) du
    Fi = []
    for d, c in zip(degs, norms):
        val = mp.quad(lambda t: mp.legendre(d, t)*mp.exp(-L*t/2), [-1, 1])
        Fi.append(c*L*val)
    const = mp.euler + mp.log(mp.pi) + mp.log(1 - mp.exp(-4*L))
    # prime powers n with log n < 2L
    pp = []
    nmax = int(mp.floor(mp.exp(2*L)))
    for n in range(2, nmax + 1):
        if mp.log(n) < 2*L:
            fac = sp.factorint(n)
            if len(fac) == 1:
                p, e = list(fac.items())[0]
                pp.append((n, mp.log(p)))
    A = mp.matrix(N, N)
    for i in range(N):
        for j in range(i, N):
            cprod = mp.sqrt(mp.mpf((2*degs[i] + 1)*(2*degs[j] + 1)))/2
            f = polys[(i, j)]
            g0 = mp.mpf(1) if i == j else mp.mpf(0)
            def gfun(x):
                return cprod*f(x/L)
            def integrand(x):
                # limit x->0 is -3 g(0)/2
                if x == 0:
                    return -mp.mpf(3)/2*g0
                gx = gfun(x)
                return 2*(mp.exp(-2*x)*g0 - mp.exp(-x/2)*gx)/(1 - mp.exp(-2*x))
            I = mp.quad(integrand, [0, L]) + mp.quad(integrand, [L, 2*L])
            val = 2*Fi[i]*Fi[j] - const*g0 + I
            for n, lam in pp:
                val -= 2*lam/mp.sqrt(n)*gfun(mp.log(n))
            A[i, j] = val
            A[j, i] = val
    return A

if __name__ == '__main__':
    t0 = time.time()
    print("Building exact Legendre convolution polynomials up to degree", 2*(N-1), "...", flush=True)
    polys = make_convolution_polynomials(N)
    print("  done in %.1f s" % (time.time() - t0), flush=True)
    for L in [0.5, 0.8]:
        t1 = time.time()
        A = build_matrix(L, N, polys, dps=50)
        eigs = mp.eigsy(A, eigvals_only=True)
        print("\nL = %s, N = %d even Legendre modes (degrees 0,2,...,%d)" % (L, N, 2*(N-1)))
        print("  assembly time %.1f s" % (time.time() - t1))
        print("  smallest eigenvalue = %s" % mp.nstr(min(eigs), 30))
        print("  first six eigenvalues:")
        for e in eigs[:6]:
            print("    %s" % mp.nstr(e, 20))
        # convergence with truncated basis
        print("  smallest eigenvalue of top-left n x n blocks:")
        for n in [4, 6, 8, 10, 12, 16]:
            An = A[:n, :n]
            en = mp.eigsy(An, eigvals_only=True)
            print("    n=%2d : %s" % (n, mp.nstr(min(en), 20)))
