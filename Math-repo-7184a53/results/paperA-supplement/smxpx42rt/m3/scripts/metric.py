"""Finite metric groups (A,q): q: A -> Q/Z, nondegenerate polar form.
Parameterisation: A = prod_i Z/n_i, q(x) = sum_i a_i x_i^2/n_i^2
  + sum_{i<j} c_ij x_i x_j/gcd(n_i,n_j)  (mod 1),
with n_i | 2 a_i.  This parametrises all quadratic forms with polar b:
  b(x,y) = q(x+y)-q(x)-q(y)
         = sum_i 2 a_i x_i y_i/n_i^2 + sum_{i<j} c_ij(x_i y_j + x_j y_i)/gcd(n_i,n_j).
"""
from fractions import Fraction
from math import gcd, lcm
import itertools
from cyc import gauss_sum_c, Cyc

def _mods_from_blocks(blocks):
    mods = []
    for bl in blocks:
        if bl[0] == 'C':
            _, n, num, den = bl
            mods.append(n)
        elif bl[0] == 'U':
            _, p, k, u = bl
            mods.append(p**k)
        elif bl[0] in ('E','F'):
            _, r = bl
            mods += [2**r, 2**r]
        elif bl[0] == 'Z':  # generic cyclic ('Z', n, num, den): q=num*x^2/den
            _, n, num, den = bl
            mods.append(n)
        else:
            raise ValueError(bl)
    return tuple(mods)

class MG:
    def __init__(self, mods, a, c=None):
        self.mods = tuple(int(m) for m in mods)
        self.r = len(self.mods)
        self.a = tuple(int(x) % (self.mods[i]**2) for i, x in enumerate(a))
        self.c = {}
        if c:
            for (i, j), v in c.items():
                i, j = (i, j) if i < j else (j, i)
                g = gcd(self.mods[i], self.mods[j])
                self.c[(i, j)] = int(v) % g
        # validation
        for i, n in enumerate(self.mods):
            assert (2 * self.a[i]) % n == 0, ("constraint n|2a", self.mods, self.a, i)
    @staticmethod
    def from_blocks(blocks):
        """Build orthogonal sum from blocks:
        ('C', r, t): Z/2^r, q = t x^2/2^{r+1}
        ('E', r): (Z/2^r)^2, q = xy/2^r
        ('F', r): (Z/2^r)^2, q = (x^2+xy+y^2)/2^r
        ('U', p, k, u): Z/p^k, q = u x^2/p^k  (p odd)
        ('Z', n, num, den): Z/n, q = num x^2/den
        """
        mods = []; a = []; c = {}
        offset = 0
        for bl in blocks:
            if bl[0] == 'C':
                _, r, t = bl
                n = 2**r
                mods.append(n)
                # q = t x^2 / 2^{r+1} = t*(2^{r-1}) x^2 / 2^{2r}?  need a/n^2
                # a = t * n^2 / 2^{r+1} = t * 2^{2r-r-1} = t*2^{r-1}
                av = t * 2**(r-1)
                assert (2*av) % n == 0
                a.append(av)
                offset += 1
            elif bl[0] == 'U':
                _, p, k, u = bl
                n = p**k
                mods.append(n)
                a.append(u * n)  # q = u x^2 / n = (u n) x^2 / n^2
                offset += 1
            elif bl[0] == 'Z':
                _, n, num, den = bl
                mods.append(n)
                av = Fraction(num * n * n, den)
                assert av.denominator == 1, bl
                a.append(int(av))
                offset += 1
            elif bl[0] == 'E':
                _, r = bl
                m = 2**r
                mods += [m, m]; a += [0, 0]
                c[(offset, offset+1)] = 1
                offset += 2
            elif bl[0] == 'F':
                _, r = bl
                m = 2**r
                mods += [m, m]; a += [m, m]
                c[(offset, offset+1)] = 1
                offset += 2
            else:
                raise ValueError(bl)
        return MG(tuple(mods), tuple(a), c)
    def size(self):
        s = 1
        for m in self.mods: s *= m
        return s
    def elem(self):
        return itertools.product(*[range(m) for m in self.mods])
    def q(self, x):
        v = Fraction(0)
        for i, n in enumerate(self.mods):
            if x[i]:
                v += Fraction(self.a[i] * x[i] * x[i], n * n)
        for (i, j), cc in self.c.items():
            if x[i] and x[j]:
                g = gcd(self.mods[i], self.mods[j])
                v += Fraction(cc * x[i] * x[j], g)
        return v % 1
    def b(self, x, y):
        v = Fraction(0)
        for i, n in enumerate(self.mods):
            if x[i] and y[i]:
                v += Fraction(2 * self.a[i] * x[i] * y[i], n * n)
        for (i, j), cc in self.c.items():
            g = gcd(self.mods[i], self.mods[j])
            if x[i] and y[j]:
                v += Fraction(cc * x[i] * y[j], g)
            if x[j] and y[i]:
                v += Fraction(cc * x[j] * y[i], g)
        return v % 1
    def qvals(self):
        return {x: self.q(x) for x in self.elem()}
    def neg(self):
        mods = self.mods
        a2 = tuple((-x) % (n*n) for x, n in zip(self.a, self.mods))
        c2 = {}
        for (i, j), cc in self.c.items():
            g = gcd(self.mods[i], self.mods[j])
            c2[(i, j)] = (-cc) % g
        return MG(mods, a2, c2)
    def is_nondegenerate(self):
        # check b(x, e_j)=0 for all j implies x=0
        for x in self.elem():
            if all(v == 0 for v in x): continue
            ok = True
            for j in range(self.r):
                ej = tuple(1 if k == j else 0 for k in range(self.r))
                if self.b(x, ej) != 0:
                    ok = False; break
            if ok:
                return False
        return True
    def value_dist(self):
        d = {}
        for x in self.elem():
            v = self.q(x)
            d[v] = d.get(v, 0) + 1
        return d
    def gauss_c(self, n=1):
        qv = self.qvals()
        return gauss_sum_c(self.mods, qv, n)
    def is_isotropic_subgroup(self, es):
        from collections import deque
        zero = tuple(0 for _ in range(self.r))
        gens = [tuple(e) for e in es]
        E = {zero}
        dq = deque([zero])
        while dq:
            u = dq.popleft()
            for h in gens:
                v = tuple((u[i]+h[i]) % self.mods[i] for i in range(self.r))
                if v not in E:
                    E.add(v); dq.append(v)
        for x in E:
            if self.q(x) != 0: return False
        return True
    def orthogonal(self, other):
        mods = self.mods + other.mods
        r = self.r
        a = self.a + other.a
        c = dict(self.c)
        for (i, j), v in other.c.items():
            c[(i + r, j + r)] = v
        return MG(mods, a, c)

def direct_sum(lst):
    res = MG((), ())
    for g in lst: res = res.orthogonal(g)
    return res

# ---------- automorphisms and isometry ----------
def _hom_candidates(mg, i):
    """all elements x in A with n_i x = 0."""
    ni = mg.mods[i]
    ranges = []
    for n in mg.mods:
        step = n // gcd(n, ni)
        ranges.append(range(0, n, step))
    return list(itertools.product(*ranges))

def aut_orders(mg):
    """list of tuples (images of e_i) generating all automorphisms (as tuple of elements)."""
    r = mg.r
    cand = [_hom_candidates(mg, i) for i in range(r)]
    # backtracking
    res = []
    def gen_size(imgs):
        # size of subgroup generated by imgs (and basis elements? need generate A)
        S = {tuple(0 for _ in range(r))}
        frontier = [tuple(0 for _ in range(r))]
        gens = list(imgs)
        # BFS using generators and mods
        # include standard basis? no: sigma(e_i)=imgs; group generated by imgs
        from collections import deque
        dq = deque([tuple(0 for _ in range(r))])
        while dq:
            u = dq.popleft()
            for g in gens:
                v = tuple((u[k]+g[k]) % mg.mods[k] for k in range(r))
                if v not in S:
                    S.add(v); dq.append(v)
        return len(S)
    def rec(i, chosen):
        if i == r:
            if gen_size(chosen) == mg.size():
                res.append(tuple(chosen))
            return
        # candidate must have order dividing n_i: already; just recurse
        for x in cand[i]:
            rec(i+1, chosen + [x])
    # pruning: too many? for our use groups small aut, but candidate lists size = prod gcd(n_i,n_k)
    rec(0, [])
    return res

def isometry_search(g1, g2):
    """Find sigma in Aut(A) with g2(sigma x) = g1(x) for all x (A same mods).
    Returns sigma (list of images of generators) or None."""
    assert g1.mods == g2.mods
    r = g1.r
    # quick invariants
    if g1.value_dist() != g2.value_dist():
        return None
    # backtracking over images of generators with constraints
    # candidate images for e_i: elements x with order | n_i and q2(x) == q1(e_i)
    cand = []
    for i in range(r):
        ni = g1.mods[i]
        ei = tuple(1 if k == i else 0 for k in range(r))
        target_q = g1.q(ei)
        lst = []
        for x in _hom_candidates(g1, i):
            if g2.q(x) == target_q:
                lst.append(x)
        cand.append(lst)
    # also constraints b2(image_i, image_j) = b1(e_i, e_j)
    b1 = {}
    for i in range(r):
        ei = tuple(1 if k == i else 0 for k in range(r))
        for j in range(i+1, r):
            ej = tuple(1 if k == j else 0 for k in range(r))
            b1[(i,j)] = g1.b(ei, ej)
    chosen = []
    def generates(chosen):
        S = {tuple(0 for _ in range(r))}
        from collections import deque
        dq = deque([tuple(0 for _ in range(r))])
        while dq:
            u = dq.popleft()
            for g in chosen:
                v = tuple((u[k]+g[k]) % g1.mods[k] for k in range(r))
                if v not in S:
                    S.add(v); dq.append(v)
        return len(S) == g1.size()
    def rec(i):
        if i == r:
            if generates(chosen):
                # verify full isometry
                ch = tuple(chosen)
                for x in g1.elem():
                    sx = tuple(sum(x[t]*ch[t][k] for t in range(r)) % g1.mods[k] for k in range(r))
                    if g2.q(sx) != g1.q(x):
                        return None
                return tuple(ch)
            return None
        for x in cand[i]:
            ok = True
            for j in range(i):
                # b2(x, chosen[j]) == b1(e_i, e_j)
                if g2.b(x, chosen[j]) != b1[(j, i)]:
                    ok = False; break
            if not ok: continue
            chosen.append(x)
            ans = rec(i+1)
            if ans is not None: return ans
            chosen.pop()
        return None
    return rec(0)

def same_class(g1, g2):
    if g1.mods != g2.mods: return False
    return isometry_search(g1, g2) is not None

def apply_aut(g, sigma):
    """Return new MG with q'(x)=q(sigma x), i.e. a_i,c_ij recomputed."""
    # compute q on basis vectors of new form: q'(e_i)=q(sigma(e_i)), b'(e_i,e_j)=b(sigma e_i, sigma e_j)
    r = g.r
    a2 = []
    c2 = {}
    for i in range(r):
        ei = tuple(1 if k == i else 0 for k in range(r))
        # sigma(e_i) = sigma[i]
        a2.append(int(g.q(sigma[i]) * g.mods[i]**2) % (g.mods[i]**2)) if False else None
    # easier: build q' values via formula: q'(x) = q(sum x_i sigma(e_i))
    # Recover a'_i from q'(e_i): q'(e_i) = a'_i/n_i^2
    a2 = []
    for i in range(r):
        v = g.q(sigma[i])
        av = v * g.mods[i]**2
        assert av.denominator == 1
        a2.append(int(av) % (g.mods[i]**2))
    for i in range(r):
        for j in range(i+1, r):
            gij = gcd(g.mods[i], g.mods[j])
            # b'(e_i,e_j) = b(sigma[i], sigma[j]) = c'_ij / gij
            v = g.b(sigma[i], sigma[j])
            cv = v * gij
            assert cv.denominator == 1
            c2[(i,j)] = int(cv) % gij
    return MG(g.mods, tuple(a2), c2)

def primary_part(g, p):
    """Return the p-primary subgroup of A as MG with restricted q."""
    from math import gcd
    idxs = []
    mods = []
    gens = []
    for i, n in enumerate(g.mods):
        m = n
        v = 0
        while m % p == 0:
            m //= p; v += 1
        if v > 0:
            idxs.append(i)
            mods.append(p**v)
            vec = tuple((m if k == i else 0) for k in range(g.r))
            gens.append(vec)
    if not idxs:
        return MG((), ())
    a = []
    for i, m in enumerate(mods):
        qv = g.q(gens[i])
        av = qv * m * m
        assert av.denominator == 1, (qv, m)
        a.append(int(av) % (m*m))
    c = {}
    for i in range(len(gens)):
        for j in range(i+1, len(gens)):
            gg = gcd(mods[i], mods[j])
            bv = g.b(gens[i], gens[j])
            cv = bv * gg
            assert cv.denominator == 1
            c[(i,j)] = int(cv) % gg
    return MG(tuple(mods), tuple(a), c)

def find_anti_isometry(g, want_involution=False):
    """Search sigma in Aut(A) with q(sigma x) = -q(x) (anti-isometry).
    If want_involution, also sigma^2 = id.  Returns sigma (images of generators) or None."""
    r=g.r
    from collections import deque
    if g.size() == 1:
        return tuple()
    # candidate images for e_i: x with n_i x = 0 and q(x) = -q(e_i)
    cand=[]
    for i in range(r):
        ni=g.mods[i]
        ei=tuple(1 if k==i else 0 for k in range(r))
        tq=(-g.q(ei))%1
        lst=[x for x in _hom_candidates(g,i) if g.q(x)==tq]
        cand.append(lst)
    # bilinear constraints b(x_i, x_j) = -b(e_i,e_j)
    b1={}
    for i in range(r):
        ei=tuple(1 if k==i else 0 for k in range(r))
        for j in range(i+1,r):
            ej=tuple(1 if k==j else 0 for k in range(r))
            b1[(i,j)]=(-g.b(ei,ej))%1
    def generates(chosen):
        S={tuple(0 for _ in range(r))}
        dq=deque([tuple(0 for _ in range(r))])
        while dq:
            u=dq.popleft()
            for h in chosen:
                v=tuple((u[k]+h[k])%g.mods[k] for k in range(r))
                if v not in S: S.add(v); dq.append(v)
        return len(S)==g.size()
    def apply_sigma(sigma, x):
        return tuple(sum(x[t]*sigma[t][k] for t in range(r)) % g.mods[k] for k in range(r))
    chosen=[]
    def rec(i):
        if i==r:
            if not generates(chosen): return None
            sig=tuple(chosen)
            # full check
            for x in g.elem():
                if g.q(apply_sigma(sig,x)) != (-g.q(x))%1: return None
            if want_involution:
                for j in range(r):
                    ej=tuple(1 if k==j else 0 for k in range(r))
                    if apply_sigma(sig, apply_sigma(sig, ej)) != ej:
                        return None
            return sig
        for x in cand[i]:
            ok=True
            for j in range(i):
                if g.b(x, chosen[j]) != b1[(j,i)]:
                    ok=False; break
            if not ok: continue
            chosen.append(x)
            ans=rec(i+1)
            if ans is not None: return ans
            chosen.pop()
        return None
    return rec(0)

def canonicalize(g):
    """Return isometric MG with moduli sorted nondecreasing."""
    order=sorted(range(g.r), key=lambda i: g.mods[i])
    mods=tuple(g.mods[i] for i in order)
    a=tuple(g.a[i] for i in order)
    c={}
    pos={old:new for new,old in enumerate(order)}
    for (i,j),v in g.c.items():
        ni,nj=pos[i],pos[j]
        if ni>nj: ni,nj=nj,ni
        c[(ni,nj)]=v
    return MG(mods,a,c)
