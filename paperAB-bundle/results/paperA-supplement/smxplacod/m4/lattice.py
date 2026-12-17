"""Even integral lattices: signature, discriminant form, Milgram verification."""
import sys
sys.path.insert(0, '.')
import sympy as sp
from fractions import Fraction
from math import gcd, lcm
from sympy.matrices.normalforms import smith_normal_decomp
from metric import MG, isometry_search

def signature(G):
    M = sp.Matrix(G)
    # Symmetric rational congruence diagonalisation -> inertia
    n = M.rows
    A = [[sp.Rational(G[i][j]) for j in range(n)] for i in range(n)]
    nz = n
    i = 0
    pos = neg = 0
    # simple symmetric Gaussian elimination with congruence
    import copy
    A = [[sp.Rational(G[i][j]) for j in range(n)] for i in range(n)]
    k = 0
    pos = neg = zero = 0
    while k < n:
        # find nonzero diagonal entry from k on
        piv = None
        for t in range(k, n):
            if A[t][t] != 0:
                piv = t; break
        if piv is None:
            # find nonzero off-diagonal and create diagonal via basis change
            found = None
            for t in range(k, n):
                for u in range(t+1, n):
                    if A[t][u] != 0:
                        found = (t, u); break
                if found: break
            if found is None:
                zero += n - k; break
            t, u = found
            # replace basis vector e_t by e_t + e_u: new diagonal A[t][t]+2A[t][u]+A[u][u] != 0?
            # simpler: congruence with shear
            for j in range(n):
                A[t][j] += A[u][j]
            for i2 in range(n):
                A[i2][t] += A[i2][u]
            # careful: symmetric shear done in-place upper/lower? Let's do full
            continue
        if piv != k:
            A[k], A[piv] = A[piv], A[k]
            for row in A:
                row[k], row[piv] = row[piv], row[k]
        d = A[k][k]
        if d > 0: pos += 1
        else: neg += 1
        for i2 in range(k+1, n):
            f = A[i2][k] / d
            if f != 0:
                for j in range(k, n):
                    A[i2][j] -= f * A[k][j]
                for r in range(n):
                    A[r][i2] -= f * A[r][k]
                # ensure symmetry
        k += 1
    return pos - neg, (pos, neg)

def lattice_mg(G):
    """Return MG representing (L^*/L, q_L) for even integral symmetric G."""
    n = len(G)
    Gm = sp.Matrix(G)
    S, U, V = smith_normal_decomp(Gm, domain=sp.ZZ)
    # S = U G V (diagonal)
    diag = [int(S[i, i]) for i in range(n)]
    mods = tuple(abs(d) for d in diag)
    Uinv = U.inv()
    Ginv = Gm.inv()
    M = Uinv.T * Ginv * Uinv   # rational symmetric: q(x)=1/2 x^T M x, b= x^T M y
    M = sp.Matrix(M)
    a = []
    for i in range(n):
        d = mods[i]
        if d == 1:
            a.append(0); continue
        qv = sp.Rational(M[i, i], 2)
        av = qv * d * d
        assert av.q == 1, (G, av)
        a.append(int(av) % (d*d))
    c = {}
    for i in range(n):
        for j in range(i+1, n):
            g = gcd(mods[i], mods[j])
            if g == 1: continue
            bv = M[i, j]
            cv = bv * g
            assert cv.q == 1, (G, bv)
            c[(i, j)] = int(cv) % g
    # drop mods equal 1 by restricting
    idx = [i for i in range(n) if mods[i] > 1]
    mods2 = tuple(mods[i] for i in idx)
    a2 = tuple(a[i] for i in idx)
    c2 = {}
    for (i, j), v in c.items():
        if i in idx and j in idx:
            ii, jj = idx.index(i), idx.index(j)
            c2[(ii, jj)] = v
    return MG(mods2, a2, c2)

def det(G):
    return int(sp.Matrix(G).det())

def milgram_check(G, target=None):
    mg = lattice_mg(G)
    sig, (p, q) = signature(G)
    c = mg.gauss_c()[0]
    ok = (c == sig % 8)
    if target is not None:
        iso = isometry_search(mg, target)
        ok = ok and (iso is not None)
    return ok, sig, c, mg
