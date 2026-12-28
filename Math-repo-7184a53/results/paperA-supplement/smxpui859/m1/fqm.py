"""Exact finite quadratic modules and bilinear linkings.

Representation: A = prod_i Z/n_i (mods D=diag(n_i)).
A symmetric rational matrix Q encodes
  quadratic form  q(x) = (1/2) x^T Q x  mod 1
  bilinear  form  b(x,y)= x^T Q y      mod 1
For quadratic forms Q is the polar matrix; b(x,y)=q(x+y)-q(x)-q(y)=x^T Q y.
All arithmetic exact (fractions.Fraction / ints).
"""
from fractions import Fraction
from math import gcd, lcm
from itertools import product

def lcm_list(xs):
    r = 1
    for x in xs: r = lcm(r, x)
    return r

def mat_mul(A, B):
    n = len(A); m = len(B[0]); k = len(B)
    return [[sum(A[i][t]*B[t][j] for t in range(k)) for j in range(m)] for i in range(n)]

def transpose(A):
    return [list(row) for row in zip(*A)]

def identity(r):
    return [[Fraction(int(i==j)) for j in range(r)] for i in range(r)]

def mat_sub(A, B):
    return [[A[i][j]-B[i][j] for j in range(len(A[0]))] for i in range(len(A))]

def is_integer_matrix(A):
    return all(Fraction(x).denominator == 1 for row in A for x in row)

def is_integer_even_diag(A):
    return is_integer_matrix(A) and all(int(A[i][i]) % 2 == 0 for i in range(len(A)))

class Form:
    def __init__(self, mods, Q, kind='quad'):
        """kind='quad': q(x)=(1/2)x^TQx ; kind='bil': b(x,y)=x^TQy."""
        self.mods = tuple(int(m) for m in mods)
        self.r = len(self.mods)
        self.Q = [[Fraction(Q[i][j]) for j in range(self.r)] for i in range(self.r)]
        self.kind = kind
        # symmetrize check
        for i in range(self.r):
            for j in range(self.r):
                assert self.Q[i][j] == self.Q[j][i], "Q not symmetric"
        self.D = [self.mods[i] for i in range(self.r)]
        self.size = 1
        for n in self.mods: self.size *= n
        self._validate()

    def _validate(self):
        # well-definedness: n_i Q_ij in Z for all i,j ; for quad also n_i^2 Q_ii in 2Z
        for i in range(self.r):
            for j in range(self.r):
                v = self.mods[i]*self.Q[i][j]
                assert v.denominator == 1, ("Q D not integral", i, j, self.Q[i][j], self.mods[i])
        if self.kind == 'quad':
            for i in range(self.r):
                v = self.mods[i]*self.mods[i]*self.Q[i][i]
                assert v.denominator == 1 and int(v) % 2 == 0, ("quad diag", i, self.Q[i][i])

    def elements(self):
        return product(*[range(n) for n in self.mods])

    def q(self, x):
        # (1/2) x^T Q x mod 1
        s = Fraction(0)
        for i in range(self.r):
            if x[i]:
                for j in range(self.r):
                    if x[j]:
                        s += self.Q[i][j]*x[i]*x[j]
        return (s/2) % 1

    def b(self, x, y):
        s = Fraction(0)
        for i in range(self.r):
            if x[i]:
                for j in range(self.r):
                    if y[j]:
                        s += self.Q[i][j]*x[i]*y[j]
        return s % 1

    def polar(self):
        return Form(self.mods, self.Q, kind='bil')

    def is_nondegenerate(self):
        # map A->A^v given by M = D Q integer matrix; need M Z^r + D Z^r = Z^r
        M = [[int(self.mods[i]*self.Q[i][j]) for j in range(self.r)] for i in range(self.r)]
        D = [[self.mods[i] if i==j else 0 for j in range(self.r)] for i in range(self.r)]
        return lattice_full(M, D)

    def value_distribution(self):
        cnt = {}
        for x in self.elements():
            v = self.q(x)
            cnt[v] = cnt.get(v,0)+1
        return tuple(sorted(cnt.items()))

    def __repr__(self):
        return f"Form({self.mods}, {self.Q}, {self.kind})"

def snf_diag_minors(M):
    """Return tuple of invariant factors of integer matrix M (nonzero ones)."""
    from sympy import Matrix, ZZ
    from sympy.matrices.normalforms import smith_normal_form
    A = Matrix(M)
    if A.rows == 0 or A.cols == 0:
        return ()
    S = smith_normal_form(A, domain=ZZ)
    d = [abs(int(S[i,i])) for i in range(min(S.rows,S.cols)) if S[i,i] != 0]
    return tuple(d)

def lattice_full(M, D):
    """True iff M Z^r + D Z^r = Z^r."""
    r = len(M)
    # stack [M | D] r x 2r ; cokernel Z^r / (MZ^r + DZ^r) trivial iff SNF all 1
    big = [M[i][:] + D[i][:] for i in range(r)]
    d = snf_diag_minors(big)
    return all(x == 1 for x in d) and len(d) == r

def aut_group(mods, bound_entries=True):
    """Enumerate Aut(A) as integer matrices U (lists of tuples) with D^{-1}UD integral
    and U Z^r + D Z^r = Z^r."""
    r = len(mods)
    # U_ij ranges 0..n_i-1 (since U mod D)
    ranges = []
    for i in range(r):
        for j in range(r):
            ranges.append(range(mods[i]))
    auts = []
    for vals in product(*ranges):
        U = [[vals[i*r+j] for j in range(r)] for i in range(r)]
        # check D^{-1} U D integer: n_j U_ij / n_i in Z, i.e. n_i | U_ij n_j
        ok = True
        for i in range(r):
            for j in range(r):
                if (U[i][j]*mods[j]) % mods[i] != 0:
                    ok = False; break
            if not ok: break
        if not ok: continue
        # check U maps onto: U Z^r + D Z^r = Z^r
        Dm = [[mods[i] if i==j else 0 for j in range(r)] for i in range(r)]
        if not lattice_full(U, Dm): continue
        auts.append(tuple(tuple(row) for row in U))
    return auts

def is_isometric_quad(F1, F2, auts=None, return_map=False):
    """F1,F2 same group (same mods). Test existence of U in Aut(A) with
       U^T Q1 U - Q2 integer with even diagonal."""
    assert F1.mods == F2.mods and F1.kind == F2.kind
    if auts is None: auts = aut_group(F1.mods)
    r = F1.r
    for U in auts:
        # compute U^T Q1 U
        # R = U^T Q1 U
        R = [[Fraction(0) for _ in range(r)] for _ in range(r)]
        for i in range(r):
            for j in range(r):
                s = Fraction(0)
                for a in range(r):
                    if U[a][i]:
                        for b in range(r):
                            if U[b][j]:
                                s += Fraction(U[a][i])*F1.Q[a][b]*Fraction(U[b][j])
                R[i][j] = s
        diff = mat_sub(R, F2.Q)
        if F1.kind == 'quad':
            if is_integer_even_diag(diff):
                return (True, U) if return_map else True
        else:
            if is_integer_matrix(diff):
                return (True, U) if return_map else True
    return (False, None) if return_map else False

def is_isometric_bil(B1, B2, auts=None):
    assert B1.kind == 'bil' and B2.kind == 'bil'
    return is_isometric_quad(B1, B2, auts)

# ---------- block constructors ----------
def C(r, t):
    """C_r(t) = (Z/2^r, t x^2 / 2^{r+1}); polar matrix Q = t/2^r."""
    n = 2**r
    return Form([n], [[Fraction(t, n)]], kind='quad')

def E(r):
    """E_r = ((Z/2^r)^2, xy/2^r)."""
    n = 2**r
    return Form([n,n], [[Fraction(0), Fraction(1,n)],[Fraction(1,n), Fraction(0)]], kind='quad')

def F(r):
    """F_r = ((Z/2^r)^2, (x^2+xy+y^2)/2^r): Q = (1/2^r)[[2,1],[1,2]]."""
    n = 2**r
    return Form([n,n], [[Fraction(2,n), Fraction(1,n)],[Fraction(1,n), Fraction(2,n)]], kind='quad')

def O(p, k, u):
    """O(p,k,u) = (Z/p^k, u x^2/p^k); polar Q = 2u/p^k? q=(1/2)Q x^2 = u x^2/p^k => Q=2u/p^k."""
    n = p**k
    return Form([n], [[Fraction(2*u, n)]], kind='quad')

def bil_cyclic(r, u):
    """bilinear cyclic block (Z/2^r, u xy/2^r): b=x^T Q y, Q=u/2^r."""
    n = 2**r
    return Form([n], [[Fraction(u, n)]], kind='bil')

def bil_E(r):
    n = 2**r
    return Form([n,n], [[Fraction(0), Fraction(1,n)],[Fraction(1,n), Fraction(0)]], kind='bil')

def bil_F(r):
    """polar of F_r: Q_F = (1/2^r)[[2,1],[1,2]]."""
    n = 2**r
    return Form([n,n], [[Fraction(2,n), Fraction(1,n)],[Fraction(1,n), Fraction(2,n)]], kind='bil')

def direct_sum(F1, F2):
    mods = list(F1.mods)+list(F2.mods)
    r1, r2 = F1.r, F2.r
    r = r1+r2
    Q = [[Fraction(0) for _ in range(r)] for _ in range(r)]
    for i in range(r1):
        for j in range(r1): Q[i][j] = F1.Q[i][j]
    for i in range(r2):
        for j in range(r2): Q[r1+i][r1+j] = F2.Q[i][j]
    assert F1.kind == F2.kind
    return Form(mods, Q, kind=F1.kind)

def direct_sum_list(Fs):
    if not Fs: return None
    R = Fs[0]
    for Fx in Fs[1:]:
        R = direct_sum(R, Fx)
    return R

# ---------- exact Gauss sums / c ----------
from cyc import Cyc
from sympy import factorint

def c_of_quad(F):
    """Exact c(A,q) in Z/8 for a nondegenerate quadratic form F, via
    S = sum_x zeta_N^{q(x)} in Z[zeta_N] and S = sqrt(|A|) zeta_8^c."""
    from math import lcm
    N = 8
    for x in F.elements():
        N = lcm(N, F.q(x).denominator)
    fac = factorint(F.size)
    for p in fac:
        N = lcm(N, p)
    K = Cyc(N)
    S = K.zero()
    for x in F.elements():
        e = F.q(x)*N
        assert e.denominator == 1
        S = K.add(S, K.zeta(int(e) % N))
    # check unit modulus
    assert K.eq(K.mul(S, K.conj(S)), K.scale(K.one(), F.size)), "|tau|!=1"
    # sqrt(|A|)
    sqrtA = K.one()
    for p,k in fac.items():
        if p == 2:
            sq2 = K.add(K.zeta(N//8), K.zeta(-N//8))
            assert K.eq(K.mul(sq2,sq2), K.scale(K.one(), 2))
            for _ in range(k):
                sqrtA = K.mul(sqrtA, sq2)
        else:
            def leg(a,p):
                r = pow(a % p, (p-1)//2, p)
                return 1 if r==1 else (-1 if r==p-1 else 0)
            g = K.zero()
            for a in range(1,p):
                g = K.add(g, K.scale(K.zeta(a*(N//p)), leg(a,p)))
            # g^2 = (-1)^((p-1)/2) p
            sign = 1 if ((p-1)//2)%2==0 else -1
            assert K.eq(K.mul(g,g), K.scale(K.one(), sign*p)), ("gauss p", p)
            if sign == -1:
                # sqrt(p) = zeta_4^{-1} g
                g = K.mul(K.zeta(-N//4), g)
                assert K.eq(K.mul(g,g), K.scale(K.one(), p))
            for _ in range(k):
                sqrtA = K.mul(sqrtA, g)
    z8 = K.zeta(N//8)
    for c in range(8):
        t = K.mul(sqrtA, K.zeta(c*(N//8)))
        if K.eq(t, S):
            return c
    raise ValueError("no c found")

def c_gauss(F):
    return c_of_quad(F)

if __name__ == '__main__':
    # basic tests
    for r in [1,2,3]:
        for t in [1,3,5,7]:
            if r==1 and t not in (1,3): continue
            Fq = C(r,t)
            print('C',r,t,'size',Fq.size,'nondeg',Fq.is_nondegenerate(),'c',c_gauss(Fq))
    for r in [1,2]:
        print('E',r,c_gauss(E(r)))
        print('F',r,c_gauss(F(r)))
    for (p,k,u) in [(3,1,1),(3,1,2),(3,2,1),(5,1,1),(5,1,2)]:
        print('O',p,k,u,c_gauss(O(p,k,u)))

# ---------- tensor product with an even lattice ----------
def tensor_even_lattice(F, G):
    """F: quadratic Form; G: integer symmetric positive/any definite Gram matrix of an even lattice
    (diagonal even). Returns quadratic Form on A^rk(G) with polar matrix Q_F (x) G."""
    s = len(G)
    n = F.size
    r = F.r
    # coordinates ordered (lattice coordinate i, group coordinate a)
    mods = []
    for i in range(s):
        mods += list(F.mods)
    R = r*s
    Q = [[Fraction(0) for _ in range(R)] for _ in range(R)]
    for i in range(s):
        for a in range(r):
            for j in range(s):
                for b in range(r):
                    Q[i*r+a][j*r+b] = F.Q[a][b]*G[i][j]
    return Form(mods, Q, kind='quad')

def psi(n, F):
    """Adams twist (A,q) -> (A, n q): Q -> n Q."""
    Q = [[F.Q[i][j]*n for j in range(F.r)] for i in range(F.r)]
    return Form(F.mods, Q, kind=F.kind)
