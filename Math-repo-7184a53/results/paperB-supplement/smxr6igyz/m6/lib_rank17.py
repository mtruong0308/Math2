from sage.all import matrix, ZZ, QQ, IntegralLattice, block_diagonal_matrix, vector
from fractions import Fraction
from collections import Counter, defaultdict, deque
from math import factorial
import json, sys, time, itertools

# ---------- Cartan matrices (Sage ZZ matrices) ----------
def cartan_A(n):
    M = matrix(ZZ, n, n, 0)
    for i in range(n):
        M[i, i] = 2
        if i + 1 < n:
            M[i, i + 1] = M[i + 1, i] = -1
    return M

def cartan_D(n):
    assert n >= 4
    M = matrix(ZZ, n, n, 0)
    for i in range(n):
        M[i, i] = 2
    for i in range(n - 3):
        M[i, i + 1] = M[i + 1, i] = -1
    M[n - 3, n - 2] = M[n - 2, n - 3] = -1
    M[n - 3, n - 1] = M[n - 1, n - 3] = -1
    return M

def cartan_E6():
    M = matrix(ZZ, 6, 6, 0)
    for i in range(6):
        M[i, i] = 2
    for i, j in [(0, 2), (2, 3), (3, 4), (4, 5), (1, 3)]:
        M[i, j] = M[j, i] = -1
    return M

def cartan_E7():
    return matrix(ZZ, [[2,-1,0,0,0,0,0],
                       [-1,2,-1,0,0,0,0],
                       [0,-1,2,-1,0,0,-1],
                       [0,0,-1,2,-1,0,0],
                       [0,0,0,-1,2,-1,0],
                       [0,0,0,0,-1,2,0],
                       [0,0,-1,0,0,0,2]])

def cartan_E8():
    return matrix(ZZ, [[2,-1,0,0,0,0,0,0],
                       [-1,2,-1,0,0,0,0,0],
                       [0,-1,2,-1,0,0,0,-1],
                       [0,0,-1,2,-1,0,0,0],
                       [0,0,0,-1,2,-1,0,0],
                       [0,0,0,0,-1,2,-1,0],
                       [0,0,0,0,0,-1,2,0],
                       [0,0,-1,0,0,0,0,2]])

def cartan(name):
    if name[0] == 'A':
        return cartan_A(int(name[1:]))
    if name[0] == 'D':
        return cartan_D(int(name[1:]))
    if name == 'E6':
        return cartan_E6()
    if name == 'E7':
        return cartan_E7()
    if name == 'E8':
        return cartan_E8()
    raise ValueError(name)

def component_info(name):
    """rank, determinant, |Out(irreducible)|"""
    if name[0] == 'A':
        n = int(name[1:])
        return n, n + 1, (1 if n == 1 else 2)
    if name[0] == 'D':
        n = int(name[1:])
        return n, 4, (6 if n == 4 else 2)
    if name == 'E6':
        return 6, 3, 2
    if name == 'E7':
        return 7, 2, 1
    if name == 'E8':
        return 8, 1, 1
    raise ValueError(name)

def roots_count_R(comps):
    tot = 0
    for c in comps:
        if c[0] == 'A':
            n = int(c[1:])
            tot += n * (n + 1)
        elif c[0] == 'D':
            n = int(c[1:])
            tot += 2 * n * (n - 1)
        elif c == 'E6':
            tot += 72
        elif c == 'E7':
            tot += 126
        elif c == 'E8':
            tot += 240
        else:
            raise ValueError(c)
    return tot

def weyl_order(comps):
    # |W(product)| = product |W(irreducible)|
    tot = 1
    for c in comps:
        if c[0] == 'A':
            n = int(c[1:])
            tot *= factorial(n + 1)
        elif c[0] == 'D':
            n = int(c[1:])
            tot *= (2 ** (n - 1)) * factorial(n)
        elif c == 'E6':
            tot *= 51840
        elif c == 'E7':
            tot *= 2903040
        elif c == 'E8':
            tot *= 696729600
        else:
            raise ValueError(c)
    return tot

def out_order_formula(comps):
    cnt = Counter(comps)
    o = 1
    for name, mult in cnt.items():
        _, _, oi = component_info(name)
        o *= (oi ** mult) * factorial(mult)
    return o

def enumerate_ADE_types(rank_target, maxdet):
    comps = []
    for n in range(1, rank_target + 1):
        d = n + 1
        if d <= maxdet:
            comps.append((f'A{n}', n, d))
    for n in range(4, rank_target + 1):
        if 4 <= maxdet:
            comps.append((f'D{n}', n, 4))
    for name, rk, d in [('E6', 6, 3), ('E7', 7, 2), ('E8', 8, 1)]:
        if rk <= rank_target and d <= maxdet:
            comps.append((name, rk, d))
    results = []
    def rec(start, rem, cur, det):
        if rem == 0:
            if det % 8 == 0:
                q = det // 8
                m = int(round(q ** 0.5))
                if m * m == q and 1 <= m and det <= maxdet:
                    results.append((tuple(cur), det, m))
            return
        for i in range(start, len(comps)):
            name, rk, d = comps[i]
            if rk <= rem and det * d <= maxdet:
                rec(i, rem - rk, cur + [name], det * d)
    rec(0, rank_target, [], 1)
    results.sort(key=lambda x: (x[2], x[1], x[0]))
    return results

# ---------- exact quadratic module data ----------
def to_frac(x):
    """Convert a Sage rational/integer or Python int to Fraction."""
    try:
        return Fraction(int(x.numerator()), int(x.denominator()))
    except AttributeError:
        return Fraction(x)

def inner_G(a, Gint, b):
    """a^T G b as Fraction; a,b tuples of Fraction length n."""
    n = len(a)
    s = Fraction(0)
    for i in range(n):
        ai = a[i]
        if ai:
            t = Fraction(0)
            Gi = Gint[i]
            for j in range(n):
                bj = b[j]
                if bj:
                    t += Gi[j] * bj
            s += ai * t
    return s

def add_mod1(a, b):
    return tuple((x + y) % 1 for x, y in zip(a, b))

def neg_mod1(a):
    return tuple((-x) % 1 for x in a)

def key_to_qq(key):
    return vector(QQ, [QQ(x.numerator) / QQ(x.denominator) for x in key])

class QuadModule:
    """Exact finite quadratic module A_R from a positive definite even Gram matrix."""
    def __init__(self, G):
        self.G = G
        self.n = G.nrows()
        self.Gint = [[int(G[i, j]) for j in range(self.n)] for i in range(self.n)]
        R = IntegralLattice(G)
        D = R.discriminant_group()
        raw_keys = []
        for x in D:
            v = x.lift()
            key = tuple(to_frac(v[i]) % 1 for i in range(self.n))
            raw_keys.append(key)
        key_set = set(raw_keys)
        assert len(key_set) == len(raw_keys) == int(G.det()), (len(key_set), len(raw_keys), G.det())
        # zero first, then lexicographic
        zero = tuple(Fraction(0) for _ in range(self.n))
        assert zero in key_set
        self.keys = [zero] + sorted(k for k in key_set if k != zero)
        self.N = len(self.keys)
        self.key_to_idx = {k: i for i, k in enumerate(self.keys)}
        # q values
        self.q = []
        for k in self.keys:
            q = (inner_G(k, self.Gint, k) / 2) % 1
            self.q.append(q)
        # group law
        self.add = [[0] * self.N for _ in range(self.N)]
        for i in range(self.N):
            ki = self.keys[i]
            for j in range(self.N):
                kk = add_mod1(ki, self.keys[j])
                self.add[i][j] = self.key_to_idx[kk]
        # orders
        self.order = []
        for i in range(self.N):
            cur = 0
            o = 0
            while True:
                cur = self.add[cur][i]
                o += 1
                if cur == 0:
                    break
                assert o <= self.N
            self.order.append(o)
        # polar b(i,j) = q(i+j)-q(i)-q(j) mod 1
        self.b = [[(self.q[self.add[i][j]] - self.q[i] - self.q[j]) % 1 for j in range(self.N)] for i in range(self.N)]
        # verify a sample of polar values directly against inner products
        for i in range(self.N):
            for j in range(self.N):
                direct = inner_G(self.keys[i], self.Gint, self.keys[j]) % 1
                assert direct == self.b[i][j], (i, j, direct, self.b[i][j])
        self.qdist = Counter(self.q)
        # Use Sage's invariant factors (elementary divisors are not the same convention).
        self.invariants = tuple(int(x) for x in D.invariants())

    def abelian_invariants(self):
        # from orders of elements
        cnt = Counter(self.order)
        # For finite abelian group order N, extract invariant factors
        N = self.N
        inv = []
        remaining = N
        # p-primary by checking p divides; simple generic for small N:
        primes = []
        tmp = N
        p = 2
        while p * p <= tmp:
            if tmp % p == 0:
                primes.append(p)
                while tmp % p == 0:
                    tmp //= p
            p += 1
        if tmp > 1:
            primes.append(tmp)
        for p in primes:
            # get p-part size and exponent structure: count elements of order dividing p^k
            exp = 0
            while p ** (exp + 1) <= N:
                # elements whose order divides p^(exp+1) and is p-power
                ct = 0
                for o in self.order:
                    if o == 1 or (o % p == 0 and (p ** (exp + 1)) % o == 0):
                        # ensure o is p-power
                        oo = o
                        while oo % p == 0:
                            oo //= p
                        if oo == 1:
                            ct += 1
                if ct == 0:
                    break
                exp += 1
                # cyclic exponents from |G[p^k]|
                # store
            # compute p-ranks k_i via counts |G[p^i]|
            counts = []
            k = 1
            while p ** k <= N:
                ct = 0
                for o in self.order:
                    oo = o
                    while oo % p == 0:
                        oo //= p
                    if oo == 1 and (p ** k) % o == 0:
                        ct += 1
                counts.append(ct)
                if ct == 0:
                    break
                k += 1
            # counts[i] = |G[p^(i+1)]| ; exponents are ranks differences
            prev = 1
            exps = []
            for ct in counts:
                # number of cyclic summands with exponent >= i+1 is log_p(ct/prev)
                ratio = ct // prev
                r = 0
                pp = 1
                while pp < ratio:
                    pp *= p
                    r += 1
                assert pp == ratio
                exps.append(r)
                prev = ct
            # number of summands of exact exponent j = exps[j-1]-exps[j]
            for j in range(1, len(exps) + 1):
                num = exps[j - 1] - (exps[j] if j < len(exps) else 0)
                for _ in range(num):
                    inv.append(p ** j)
        inv.sort()
        return tuple(inv)

    def act_key(self, idx, perm):
        """Action of permutation of simple roots: e_j -> e_{perm[j]}.
        Dual coordinate column y transforms to P y: out[perm[j]] = y[j]."""
        key = self.keys[idx]
        out = [Fraction(0)] * self.n
        for j in range(self.n):
            out[perm[j]] = key[j]
        return tuple(out)

    def perm_on_module(self, perm):
        """Return list map_idx: i -> image index, and verify isometry of q."""
        res = []
        for i in range(self.N):
            k = self.act_key(i, perm)
            j = self.key_to_idx.get(k)
            assert j is not None, ('perm does not preserve A_R', perm, i, k)
            res.append(j)
        # verify q and addition preserved
        for i in range(self.N):
            assert self.q[res[i]] == self.q[i], ('q not preserved', perm, i)
        return res

    def is_isotropic_subgroup(self, H):
        H = list(H)
        if 0 not in H:
            return False
        for h in H:
            if self.q[h] != 0:
                return False
        for x in H:
            for y in H:
                if self.add[x][y] not in H:
                    return False
        return True

    def isotropic_subgroups(self, m):
        if m == 1:
            return [frozenset([0])]
        res = set()
        if m == 2:
            for i in range(1, self.N):
                if self.order[i] == 2 and self.q[i] == 0:
                    H = frozenset([0, i])
                    assert len(H) == 2 and self.is_isotropic_subgroup(H)
                    res.add(H)
        elif m == 3:
            for i in range(1, self.N):
                if self.order[i] == 3 and self.q[i] == 0:
                    j = self.add[i][i]
                    H = frozenset([0, i, j])
                    assert len(H) == 3 and self.is_isotropic_subgroup(H)
                    res.add(H)
        elif m == 4:
            # cyclic C4
            for i in range(1, self.N):
                if self.order[i] == 4 and self.q[i] == 0:
                    i2 = self.add[i][i]
                    i3 = self.add[i2][i]
                    H = frozenset([0, i, i2, i3])
                    assert len(H) == 4 and self.is_isotropic_subgroup(H)
                    res.add(H)
            # V4 generated by two order-2 isotropic elements with isotropic sum
            ord2 = [i for i in range(1, self.N) if self.order[i] == 2 and self.q[i] == 0]
            for a in range(len(ord2)):
                i = ord2[a]
                for b in range(a + 1, len(ord2)):
                    j = ord2[b]
                    k = self.add[i][j]
                    if k == 0 or k == i or k == j:
                        continue
                    H = frozenset([0, i, j, k])
                    if len(H) == 4 and self.is_isotropic_subgroup(H):
                        res.add(H)
        else:
            raise ValueError(m)
        return sorted(res, key=lambda H: tuple(sorted(H)))

    def quotient(self, H):
        """Return (addQ, qQ, reps, cosets, coset_of, Hperp) for H^perp/H."""
        H = frozenset(H)
        m = len(H)
        Hperp = [x for x in range(self.N) if all(self.b[x][h] == 0 for h in H)]
        assert len(Hperp) == self.N // m
        coset_of = {}
        cosets = []
        reps = []
        for x in Hperp:
            if x in coset_of:
                continue
            cid = len(cosets)
            c = tuple(sorted(self.add[x][h] for h in H))
            assert len(c) == m
            for y in c:
                assert y in Hperp
                assert y not in coset_of
                coset_of[y] = cid
            cosets.append(c)
            reps.append(x)
        Q = len(cosets)
        assert Q == self.N // (m * m)
        # quotient addition table
        addQ = [[0] * Q for _ in range(Q)]
        for a in range(Q):
            for c in range(Q):
                z = self.add[reps[a]][reps[c]]
                addQ[a][c] = coset_of[z]
        # q well-defined
        qQ = []
        for cid, c in enumerate(cosets):
            vals = {self.q[y] for y in c}
            assert len(vals) == 1
            qQ.append(next(iter(vals)))
        return addQ, qQ, reps, cosets, coset_of, Hperp

# ---------- target Delta_3^1 ----------
def build_delta1_target():
    G = block_diagonal_matrix([cartan_A(1), cartan_A(1), cartan_E7()])
    Q = QuadModule(G)
    assert Q.N == 8
    assert Q.invariants == (2, 2, 2), Q.invariants
    assert Q.qdist == Counter({Fraction(0): 3, Fraction(1, 4): 3, Fraction(1, 2): 1, Fraction(3, 4): 1}), Q.qdist
    return G, Q

TARGET_G, TARGET_Q = build_delta1_target()

# ---------- quadratic module isometry ----------
def module_isometry_exists(add1, q1, add2, q2):
    n1 = len(add1)
    n2 = len(add2)
    if n1 != n2:
        return False
    if Counter(q1) != Counter(q2):
        return False
    # element orders
    def orders(add, n):
        ords = []
        for i in range(n):
            cur = 0
            o = 0
            while True:
                cur = add[cur][i]
                o += 1
                if cur == 0:
                    break
                if o > n:
                    return None
            ords.append(o)
        return ords
    o1 = orders(add1, n1)
    o2 = orders(add2, n2)
    if sorted(o1) != sorted(o2):
        return False
    # find minimal generators of module 1
    # subgroup generated by a set: BFS using add
    gens = []
    generated = {0}
    all_elems = set(range(n1))
    while generated != all_elems:
        g = next(iter(sorted(all_elems - generated)))
        gens.append(g)
        # recompute closure
        closed = set(generated)
        frontier = list(generated)
        while frontier:
            x = frontier.pop()
            for h in gens:
                y = add1[x][h]
                if y not in closed:
                    closed.add(y)
                    frontier.append(y)
        generated = closed
    # enumerate images of gens in target with same orders; check homomorphism/closure
    def try_map(images):
        mp = {0: 0}
        changed = True
        # start by adding gen images: map g -> image
        for g, u in zip(gens, images):
            if g in mp:
                if mp[g] != u:
                    return False
            else:
                mp[g] = u
        # close under addition
        while True:
            items = list(mp.items())
            added = False
            for x, ux in items:
                for g, u in zip(gens, images):
                    y = add1[x][g]
                    uy = add2[ux][u]
                    if y in mp:
                        if mp[y] != uy:
                            return False
                    else:
                        mp[y] = uy
                        added = True
                        if len(mp) > n1:
                            return False
            if not added:
                break
        if len(mp) != n1 or len(set(mp.values())) != n1:
            return False
        for x in range(n1):
            if q1[x] != q2[mp[x]]:
                return False
        return True
    choices = [[j for j in range(n2) if o2[j] == o1[g]] for g in gens]
    for images in itertools.product(*choices):
        if try_map(images):
            return True
    return False

# ---------- Out(R) permutations ----------
def local_outer_generators(name):
    if name[0] == 'A':
        n = int(name[1:])
        if n == 1:
            return []
        return [tuple(n - 1 - i for i in range(n))]
    if name[0] == 'D':
        n = int(name[1:])
        if n == 4:
            # center 1, leaves 0,2,3: generate S3 by swaps of leaves (0,2),(0,3)
            p1 = list(range(4)); p1[0], p1[2] = 2, 0
            p2 = list(range(4)); p2[0], p2[3] = 3, 0
            return [tuple(p1), tuple(p2)]
        # fork swap last two nodes
        p = list(range(n)); p[n - 2], p[n - 1] = n - 1, n - 2
        return [tuple(p)]
    if name == 'E6':
        perm = {0: 5, 5: 0, 2: 4, 4: 2, 1: 1, 3: 3}
        return [tuple(perm[i] for i in range(6))]
    # E7, E8
    return []

def embed_local_perm(n_total, offset, local_perm):
    rk = len(local_perm)
    out = list(range(n_total))
    for i in range(rk):
        out[offset + i] = offset + local_perm[i]
    return tuple(out)

def compose_perm(p, q):
    """Return p o q: e_j -> e_{p[q[j]]}."""
    return tuple(p[q[j]] for j in range(len(p)))

def invert_perm(p):
    inv = [0] * len(p)
    for i, j in enumerate(p):
        inv[j] = i
    return tuple(inv)

def out_generators(comps):
    n = sum(component_info(c)[0] for c in comps)
    offsets = []
    off = 0
    for c in comps:
        rk = component_info(c)[0]
        offsets.append(off)
        off += rk
    gens = []
    # irreducible diagram automorphisms
    for c, off in zip(comps, offsets):
        for lp in local_outer_generators(c):
            gens.append(embed_local_perm(n, off, lp))
    # permutations of isomorphic factors
    by_name = defaultdict(list)
    for idx, c in enumerate(comps):
        by_name[c].append(idx)
    for name, lst in by_name.items():
        rk = component_info(name)[0]
        for t in range(len(lst) - 1):
            i1, i2 = lst[t], lst[t + 1]
            o1, o2 = offsets[i1], offsets[i2]
            p = list(range(n))
            for k in range(rk):
                p[o1 + k], p[o2 + k] = o2 + k, o1 + k
            gens.append(tuple(p))
    # deduplicate, identity excluded
    ident = tuple(range(n))
    uniq = []
    seen = set()
    for p in gens:
        if p != ident and p not in seen:
            seen.add(p)
            uniq.append(p)
    return uniq

def generate_group(gens, n, limit=100000):
    ident = tuple(range(n))
    group = {ident}
    frontier = [ident]
    while frontier:
        cur = []
        for g in frontier:
            for p in gens:
                h = compose_perm(g, p)
                if h not in group:
                    group.add(h)
                    cur.append(h)
                    if len(group) > limit:
                        raise RuntimeError('Out group too large')
        frontier = cur
    return list(group)

def verify_perm_isometry(G, perm):
    n = G.nrows()
    P = matrix(ZZ, n, n, 0)
    for j in range(n):
        P[perm[j], j] = 1
    # check P^T G P == G
    lhs = P.transpose() * G * P
    return lhs == G

def perm_order(perm):
    n = len(perm)
    ident = tuple(range(n))
    cur = tuple(range(n))
    for k in range(1, 1000):
        cur = compose_perm(cur, perm)
        if cur == ident:
            return k
    raise RuntimeError('order too large')
