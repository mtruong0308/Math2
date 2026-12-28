"""Exact enumeration of positive definite even integral lattices of rank r and
determinant D (small), via Minkowski-reduced bases with rigorous Minkowski
bound.  Only the SET of discriminant forms is needed; duplicate lattices are
harmless.

Minkowski's convex body theorem: for a positive definite lattice of rank k and
determinant delta, lambda_1^2 <= gamma_k * delta^(1/k) with
gamma_k = (4/pi) Gamma(k/2+1)^(2/k).
We use exact rational upper bounds U_k >= gamma_k^k.
"""
from fractions import Fraction
import itertools

# safe rational upper bounds for gamma_k^k (Minkowski bound)
U = {1: 1, 2: 2, 3: Fraction(37,10), 4: 11, 5: 37,
     6: 154, 7: 734, 8: 4000}

def det_int(M):
    n = len(M)
    if n == 0:
        return 1
    A = [[int(x) for x in row] for row in M]
    sign = 1
    prev = 1
    for c in range(n-1):
        if A[c][c] == 0:
            piv = None
            for r in range(c+1, n):
                if A[r][c] != 0:
                    piv = r; break
            if piv is None:
                return 0
            A[c], A[piv] = A[piv], A[c]
            sign = -sign
        for r in range(c+1, n):
            for cc in range(c+1, n):
                A[r][cc] = (A[r][cc]*A[c][c] - A[r][c]*A[c][cc]) // prev
            A[r][c] = 0
        prev = A[c][c]
    return sign * A[n-1][n-1]

def inv_sym(M):
    """Inverse of symmetric positive definite matrix (exact Fractions)."""
    n = len(M)
    A = [[Fraction(M[i][j]) for j in range(n)] + [Fraction(1 if i==j else 0) for j in range(n)] for i in range(n)]
    for c in range(n):
        piv = None
        for r in range(c, n):
            if A[r][c] != 0:
                piv = r; break
        assert piv is not None
        A[c], A[piv] = A[piv], A[c]
        pv = A[c][c]
        A[c] = [x/pv for x in A[c]]
        for r in range(n):
            if r != c and A[r][c] != 0:
                f = A[r][c]
                A[r] = [A[r][k] - f*A[c][k] for k in range(2*n)]
    return [[A[i][n+j] for j in range(n)] for i in range(n)]

def qform(v, Minv):
    i = len(v)
    return sum(Fraction(v[a]) * Minv[a][b] * Fraction(v[b]) for a in range(i) for b in range(i))

def even_forms(r, D, verbose=False):
    """All Minkowski-reduced even positive definite Gram matrices of rank r
    with determinant D."""
    results = []
    def rec(i, G, detG):
        if i == r:
            if detG == D:
                results.append([row[:] for row in G])
            return
        k = r - i
        ranges = [range(-(G[j][j]//2), G[j][j]//2 + 1) for j in range(i)]
        Minv = inv_sym(G) if i > 0 else []
        for v in itertools.product(*ranges):
            q = qform(v, Minv) if i > 0 else Fraction(0)
            a = int(q // 2) + 1
            while True:
                gii = 2*a
                s = Fraction(gii) - q
                if s <= 0:
                    a += 1; continue
                if s**k > Fraction(U[k]) * Fraction(D, detG):
                    break
                Gnew = [row[:] + [v[j]] for j, row in enumerate(G)]
                Gnew.append(list(v) + [gii])
                detnew = detG * s
                if detnew.denominator == 1:
                    rec(i+1, Gnew, int(detnew))
                a += 1
    rec(0, [], 1)
    return results

if __name__ == "__main__":
    import sys, time
    r = int(sys.argv[1]); D = int(sys.argv[2])
    t0 = time.time()
    fs = even_forms(r, D)
    print("rank", r, "det", D, "count", len(fs), "time %.2f" % (time.time()-t0))
    for G in fs[:20]:
        print(G)
