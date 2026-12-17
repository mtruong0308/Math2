from fractions import Fraction
import cmath, math, itertools
from sympy import Matrix, eye, zeros
from sympy.matrices.normalforms import smith_normal_form

def is_hermitian(A, B):
    n = len(A)
    # A symmetric, B skew-symmetric
    return all(A[i][j] == A[j][i] for i in range(n) for j in range(n)) and \
           all(B[i][j] == -B[j][i] for i in range(n) for j in range(n))

def HZ_from_AB(A, B):
    n = len(A)
    M = zeros(2*n, 2*n)
    for i in range(n):
        for j in range(n):
            M[i, j] = A[i][j]
            M[i, n+j] = -B[i][j]
            M[n+i, j] = B[i][j]
            M[n+i, n+j] = A[i][j]
    return M

def v2_int(x):
    x = abs(int(x))
    if x == 0:
        return 10**9
    v = 0
    while x % 2 == 0:
        x //= 2
        v += 1
    return v

def inv_mod_2k(a, k):
    # a odd, inverse mod 2^k
    if k == 0:
        return 0
    return pow(a % (1 << k), -1, 1 << k)

def two_adic_class(q):
    """Return (residue, k) such that q = residue/2^k in Q_2/Z_2, 0 <= residue < 2^k."""
    if q == 0:
        return (0, 0)
    from math import gcd
    num, den = q.numerator, q.denominator
    g = gcd(abs(num), den)
    num //= g; den //= g
    k = 0
    while den % 2 == 0:
        den //= 2
        k += 1
    if k == 0:
        return (0, 0)
    inv = inv_mod_2k(den, k)
    r = (num % (1 << k)) * inv % (1 << k)
    return (r, k)

def discriminant_form(A, B):
    """Given Hermitian H=A+iB integral over Z_2[i].
    Returns dict with group invariants, elements q-classes, Brown invariant."""
    n = len(A)
    assert is_hermitian(A, B), "not Hermitian"
    HZ = HZ_from_AB(A, B)
    import sympy as sp
    from sympy.matrices.normalforms import smith_normal_decomp
    Dm, U, V = smith_normal_decomp(HZ)
    Dm = Matrix(Dm); U = Matrix(U); V = Matrix(V)
    assert U * HZ * V == Dm, "SNF decomposition failed"
    diag = [int(Dm[i, i]) for i in range(2*n)]
    diag = [abs(d) for d in diag]
    vs = [v2_int(d) for d in diag]
    def to_frac_mat(M):
        out=[]
        for i in range(M.rows):
            row=[]
            for j in range(M.cols):
                x=M[i,j]
                row.append(Fraction(int(sp.numer(x)), int(sp.denom(x))))
            out.append(row)
        return out
    Vf = to_frac_mat(V)
    # group A = prod Z/2^{1+vs[i]}; elements y_i mod 2^{1+vs[i]}
    exps = [1 + v for v in vs]
    order = 1
    for e in exps:
        order *= (1 << e)
    qs = []
    for y in itertools.product(*[range(1 << e) for e in exps]):
        # x = (1/2) V * D^{-1} * y  (over Q; odd denominators are 2-adic units)
        vec = []
        for i in range(2*n):
            s = Fraction(0)
            for j in range(2*n):
                if y[j] != 0:
                    s += Vf[i][j] * Fraction(y[j], diag[j])
            vec.append(s / 2)
        a = vec[:n]; b = vec[n:]
        # q = a^T A a + b^T A b + a^T(B^T - B)b
        q = Fraction(0)
        for i in range(n):
            for j in range(n):
                q += a[i] * A[i][j] * a[j] + b[i] * A[i][j] * b[j]
                q += a[i] * (B[j][i] - B[i][j]) * b[j]
        qs.append(two_adic_class(q))
    K = max([k for r, k in qs] + [0])
    tau = sum(cmath.exp(2j * math.pi * (r * (1 << (K - k)) if k > 0 else r) / (1 << K)) for r, k in qs)
    tau /= math.sqrt(order)
    beta = None
    for bta in range(8):
        if abs(tau - cmath.exp(2j * math.pi * bta / 8)) < 1e-6:
            beta = bta
            break
    from collections import Counter
    cnt = Counter(qs)
    # distribution by (element order, q)
    def elem_order(y):
        best=0
        for yi,ei in zip(y,exps):
            if yi==0:
                v=0
            else:
                v=0
                yy=yi
                while yy % 2 == 0:
                    yy//=2; v+=1
                v=ei-v
            best=max(best,v)
        return 1<<best
    oq=[(elem_order(y), qs[idx]) for idx,y in enumerate(itertools.product(*[range(1 << e) for e in exps]))]
    oq_counts=Counter(oq)
    return dict(n=n, order=order, exps=exps, beta=beta, tau=tau,
                q_counts=cnt, oq_counts=oq_counts, q_table=qs, K=K, vs=vs, diag=diag)

def print_form(name, res):
    print(f"=== {name} ===")
    print("rank over R:", res['n'], " |A|=", res['order'], " A ≅ prod Z/2^e with e=", sorted(res['exps']))
    print("Brown beta =", res['beta'], " tau=", res['tau'])
    # print counts by value as fraction of denominator 2^K
    K = res['K']
    items = sorted(res['q_counts'].items(), key=lambda kv: (kv[0][1], kv[0][0]))
    print("q-value distribution:", [(f"{r}/{1<<k}" if k>0 else "0", c) for (r,k),c in items])
    print()

if __name__ == "__main__":
    # rank 1 blocks <a>: H=[a]
    for a in [1,3,5,2,6,4]:
        res = discriminant_form([[a]], [[0]])
        print_form(f"rank1 <{a}>", res)
    # hyperbolic H(0)=[[0,1],[1,0]] real
    res = discriminant_form([[0,1],[1,0]], [[0,0],[0,0]])
    print_form("H(0)", res)
    # H'=[[2,1],[1,2]]
    res = discriminant_form([[2,1],[1,2]], [[0,0],[0,0]])
    print_form("H'=[[2,1],[1,2]]", res)
    # A(0,0)=[[1,1],[1,-2]]
    res = discriminant_form([[1,1],[1,-2]], [[0,0],[0,0]])
    print_form("A(0,0)=[[1,1],[1,-2]]", res)
