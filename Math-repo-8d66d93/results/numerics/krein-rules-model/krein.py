"""Exact-arithmetic reference model of the Krein machine of results/tex/krein-qc.tex, sec. 2.

Everything is computed over the Gaussian rationals Q(i) with Fraction components:
no floating point is used anywhere, so every reported number is a certificate.

Conventions taken verbatim from the paper:
  * Krein space: Hermitian involution eta (eta^* = eta, eta^2 = 1, at least one
    negative eigenvalue), <u,v>_eta = u^* eta v, state = psi with <psi,psi>_eta = 1.
  * gate: U^* eta U = eta.
  * measurement: family (M_a) with sum_a M_a^* eta M_a = eta; weight
    w_a(psi) = <M_a psi, M_a psi>_eta.
  * run: instructions in order (gates and measurements); a distinguished
    post-selected outcome a0 of a distinguished post-selection measurement, and a
    distinguished accepting measurement with accepting set Acc.
  * answer law (paper Thm 3.3): W_post = <L_post psi0|eta|L_post psi0>,
    W_acc = <L_acc psi0|eta|L_acc psi0>, where an unrecorded measurement is replaced
    by  sum_a M_a,  the post-selected one by M_{a0},  and the accepting one by
    sum_{a in Acc} M_a.
  * decision rules evaluated: threshold (paper), linearised threshold, equality,
    lambda-equality, one-sided, zero test.
"""

from fractions import Fraction as Fr
from math import lcm


# ----------------------------------------------------------------- Gaussian rationals
class GQ:
    """a + bi with a, b rationals."""

    __slots__ = ("a", "b")

    def __init__(self, a, b=0):
        self.a = Fr(a)
        self.b = Fr(b)

    def __add__(self, o):
        o = as_gq(o); return GQ(self.a + o.a, self.b + o.b)

    def __sub__(self, o):
        o = as_gq(o); return GQ(self.a - o.a, self.b - o.b)

    def __neg__(self):
        return GQ(-self.a, -self.b)

    def __mul__(self, o):
        o = as_gq(o)
        return GQ(self.a * o.a - self.b * o.b, self.a * o.b + self.b * o.a)

    __rmul__ = __mul__

    def __truediv__(self, o):
        o = as_gq(o)
        d = o.a * o.a + o.b * o.b
        if d == 0:
            raise ZeroDivisionError
        return GQ((self.a * o.a + self.b * o.b) / d, (self.b * o.a - self.a * o.b) / d)

    def conj(self):
        return GQ(self.a, -self.b)

    def is_zero(self):
        return self.a == 0 and self.b == 0

    def __eq__(self, o):
        o = as_gq(o); return self.a == o.a and self.b == o.b

    def __hash__(self):
        return hash((self.a, self.b))

    def __repr__(self):
        if self.b == 0:
            return str(self.a)
        if self.a == 0:
            return f"{self.b}i"
        return f"({self.a}{'+' if self.b > 0 else '-'}{abs(self.b)}i)"


def as_gq(x):
    return x if isinstance(x, GQ) else GQ(x)


ZERO = GQ(0)
ONE = GQ(1)


# ----------------------------------------------------------------- matrices
def mat(rows):
    return tuple(tuple(as_gq(x) for x in r) for r in rows)


def dim(A):
    return len(A)


def mzero(n, m=None):
    m = n if m is None else m
    return mat([[0] * m for _ in range(n)])


def mident(n):
    return mat([[1 if i == j else 0 for j in range(n)] for i in range(n)])


def madd(A, B):
    return tuple(tuple(x + y for x, y in zip(ra, rb)) for ra, rb in zip(A, B))


def msub(A, B):
    return tuple(tuple(x - y for x, y in zip(ra, rb)) for ra, rb in zip(A, B))


def mmul(A, B):
    n, k, m = len(A), len(B), len(B[0])
    out = []
    for i in range(n):
        row = []
        for j in range(m):
            s = ZERO
            for t in range(k):
                s = s + A[i][t] * B[t][j]
            row.append(s)
        out.append(tuple(row))
    return tuple(out)


def msum(A_list):
    if not A_list:
        raise ValueError("empty sum")
    acc = A_list[0]
    for A in A_list[1:]:
        acc = madd(acc, A)
    return acc


def adj(A):
    n, m = len(A), len(A[0])
    return tuple(tuple(A[j][i].conj() for j in range(n)) for i in range(m))


def meq(A, B):
    return all(x == y for ra, rb in zip(A, B) for x, y in zip(ra, rb))


def mapply(A, v):
    return tuple(sum((A[i][j] * v[j] for j in range(len(v))), ZERO) for i in range(len(A)))


def ennorm(v, eta):
    """<v,v>_eta = v^* eta v, exact."""
    Ev = mapply(eta, v)
    s = ZERO
    for i in range(len(v)):
        s = s + v[i].conj() * Ev[i]
    return s


def iszerovec(v):
    return all(x.is_zero() for x in v)


def denom(A):
    """common denominator D with all entries A_ij * D Gaussian integral."""
    D = 1
    for row in A:
        for x in row:
            D = lcm(D, x.a.denominator, x.b.denominator)
    return D


def signature(eta):
    """(p,q) for a Hermitian involution: eigenvalues +-1, so p = (N+tr)/2, q = (N-tr)/2."""
    N = dim(eta)
    tr = sum((eta[i][i] for i in range(N)), ZERO)
    if tr.b != 0:
        raise ValueError("non-real trace")
    p = Fr(N + tr.a) / 2
    q = Fr(N - tr.a) / 2
    if p.denominator != 1 or q.denominator != 1:
        raise ValueError("not an involution")
    return int(p), int(q)


# ----------------------------------------------------------------- the machine
class Machine:
    """A single machine (one input length).  `programme` is a list of instructions:
    ('gate', U)  or  ('measure', family, tag)  with tag in {'post','acc','plain'}.
    """

    def __init__(self, eta, programme, post_outcome, acc_set, name="machine"):
        self.eta = eta
        self.N = dim(eta)
        self.programme = programme
        self.post_outcome = post_outcome     # index a0 in the post-selected family
        self.acc_set = tuple(acc_set)        # indices Acc in the accepting family
        self.name = name
        self.psi0 = tuple([ONE] + [ZERO] * (self.N - 1))

    # ---- product operators of the answer law
    def _product(self, mode):
        n = self.N
        L = mident(n)
        for ins in self.programme:
            if ins[0] == "gate":
                L = mmul(ins[1], L)
                continue
            _, fam, tag = ins
            if tag == "post":
                if mode == "post":
                    M = fam[self.post_outcome]
                else:  # acc: post-selection is applied in both products
                    M = fam[self.post_outcome]
            elif tag == "acc":
                if mode == "post":
                    M = msum(fam)          # unrecorded: sum_a M_a
                else:
                    M = msum([fam[i] for i in self.acc_set])
            else:
                M = msum(fam)              # unrecorded
            L = mmul(M, L)
        return L

    def L_post(self):
        return self._product("post")

    def L_acc(self):
        return self._product("acc")

    def weights(self):
        Lp, La = self.L_post(), self.L_acc()
        Wp = ennorm(mapply(Lp, self.psi0), self.eta)
        Wa = ennorm(mapply(La, self.psi0), self.eta)
        for W in (Wp, Wa):
            if W.b != 0:
                raise ArithmeticError("non-real weight")
        return Wa.a, Wp.a

    # ---- audit of the definition's clauses
    def audit(self):
        rep = {}
        e = self.eta
        rep["eta_hermitian"] = meq(adj(e), e)
        rep["eta_square_one"] = meq(mmul(e, e), mident(self.N))
        rep["signature"] = signature(e)
        rep["eta_indefinite"] = signature(e)[1] >= 1
        rep["state_eta_norm"] = ennorm(self.psi0, e)
        gates, fams = [], []
        for ins in self.programme:
            if ins[0] == "gate":
                U = ins[1]
                gates.append((meq(mmul(mmul(adj(U), e), U), e), denom(U)))
            else:
                fam = ins[1]
                fams.append(fam)
        rep["gates_eta_unitary"] = all(g[0] for g in gates)
        rep["gate_denominators"] = [g[1] for g in gates]
        rep["families_complete"] = all(meq(msum([mmul(mmul(adj(M), e), M) for M in fam]), e) for fam in fams)
        rep["families_projective"] = all(meq(mmul(M, M), M) for fam in fams for M in fam)
        rep["families_eta_selfadjoint"] = all(meq(mmul(e, M), mmul(adj(M), e)) for fam in fams for M in fam)
        rep["families_sum_identity"] = all(meq(msum(fam), mident(self.N)) for fam in fams)
        # eta-orthogonality of each family: M_a^* eta M_b = delta_ab * ... (iff projective)
        def orth(fam):
            n = len(fam)
            return all(meq(mmul(mmul(adj(fam[a]), e), fam[b]), mzero(self.N))
                       for a in range(n) for b in range(n) if a != b)
        rep["families_eta_orthogonal"] = all(orth(fam) for fam in fams)
        # strong grading (K2): gates and measurement operators block diagonal, i.e. commute with eta
        rep["block_diagonal"] = (all(meq(mmul(e, ins[1]), mmul(ins[1], e)) for ins in self.programme if ins[0] == "gate")
                                 and all(meq(mmul(e, M), mmul(M, e)) for fam in fams for M in fam))
        rep["family_denominators"] = [[denom(M) for M in fam] for fam in fams]
        rep["n_instructions"] = len(self.programme)
        rep["dimension"] = self.N
        return rep

    # ---- the rules
    def rules(self, lam=Fr(2)):
        Wa, Wp = self.weights()
        r = {}
        r["threshold_ratio"] = (Wp > 0) and (Wa / Wp >= Fr(2, 3))
        r["threshold_linear"] = (3 * Wa - 2 * Wp) >= 0
        r["equality"] = (Wa == Wp)
        r["lambda_equality"] = (Wa == lam * Wp)
        r["one_sided"] = (Wa > Wp)
        r["zero_test"] = (Wa == 0)
        return r

    # ---- GapP numerators of the paper's Theorem 3.2
    def numerators(self):
        Wa, Wp = self.weights()
        m = len(self.programme)
        D = 1
        for ins in self.programme:
            if ins[0] == "gate":
                D = D * denom(ins[1])
            else:
                for M in ins[1]:
                    D = D * denom(M)
        Dm = D ** (2 * m)
        Fa, Fp = Wa * Dm, Wp * Dm
        return dict(m=m, D=D, D2m=Dm, F_acc=Fa, F_post=Fp,
                    integral=(Fa.denominator == 1 and Fp.denominator == 1))
