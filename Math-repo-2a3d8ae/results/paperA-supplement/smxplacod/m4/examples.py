import sys
sys.path.insert(0, '.')
from cyc import gauss_c_list, gauss_sum_c, sum_roots, cyc_is_real, cyc_conj, cyc_norm2, Cyc
from metric import MG, direct_sum
from fractions import Fraction

# 1. order-12 non-injective example
g12 = MG.from_blocks([('C',1,1),('C',1,1),('U',3,1,2)])
print("order12:", g12.mods, g12.a, g12.c, "size", g12.size(), "nondeg", g12.is_nondegenerate())
print("  q basis:", [g12.q(tuple(1 if k==i else 0 for k in range(g12.r))) for i in range(g12.r)])
print("  c =", g12.gauss_c()[0], " dist =", {str(k):v for k,v in sorted(g12.value_dist().items())})
qv = list(g12.qvals().values())
for n in [1,2,3,4,5,6]:
    s,M = sum_roots(qv, n)
    print("  tau_%d: real=%s |tau|^2=%s" % (n, cyc_is_real(s), cyc_norm2(s)))

# 2. Z25 q=a^2/25
g25 = MG.from_blocks([('U',5,2,1)])
print("\nZ25:", g25.mods, g25.a, "c=", g25.gauss_c()[0], "nondeg", g25.is_nondegenerate())
def check_map(g, sigma, anti=False):
    for x in g.elem():
        sx = tuple(sum(x[t]*sigma[t][k] for t in range(g.r)) % g.mods[k] for k in range(g.r))
        v = g.q(sx); tgt = (-g.q(x)) % 1 if anti else g.q(x)
        if v != tgt: return False, x
    return True, None
print("  x->7x anti?", check_map(g25, ((7,),), anti=True)[0])
print("  x->18x anti?", check_map(g25, ((18,),), anti=True)[0])

# 3. A0 order 64 creation
gA0 = MG.from_blocks([('C',3,1),('C',3,3)])
print("\nA0 (Z8^2, q=(x^2+3y^2)/16):", gA0.mods, gA0.a, "c=", gA0.gauss_c()[0])
print("  dist:", {str(k):v for k,v in sorted(gA0.value_dist().items())})
K0gen = [(4,4)]
print("  K0 isotropic?", gA0.is_isotropic_subgroup(K0gen))
def condensation(g, gens):
    from collections import deque
    S = {tuple(0 for _ in range(g.r))}
    dq = deque([tuple(0 for _ in range(g.r))])
    gens = [tuple(x) for x in gens]
    while dq:
        u = dq.popleft()
        for h in gens:
            v = tuple((u[k]+h[k]) % g.mods[k] for k in range(g.r))
            if v not in S:
                S.add(v); dq.append(v)
    K = S
    Kp = set(x for x in g.elem() if all(g.b(x, k) == 0 for k in K))
    unseen = set(Kp); reps = []
    while unseen:
        x = next(iter(unseen))
        coset = {tuple((x[t]+kk[t]) % g.mods[t] for t in range(g.r)) for kk in K}
        reps.append(x); unseen -= coset
    vals = [g.q(r) for r in reps]
    # group structure of quotient: compute orders of elements
    orders = []
    for r in reps:
        # order of coset r+K
        cur = tuple(0 for _ in range(g.r)); o = 1
        while True:
            cur = tuple((cur[k]+r[k]) % g.mods[k] for k in range(g.r))
            if cur in K: break
            o += 1
        orders.append(o)
    return K, Kp, reps, vals, sorted(orders)

K, Kp, reps, vals, ords = condensation(gA0, K0gen)
print("  |K|=%d |K^perp|=%d |Q|=%d orders=%s" % (len(K), len(Kp), len(reps), ords))
print("  Q0 c =", gauss_c_list(vals)[0])
qQ0 = MG((4,4), (12,4), {(0,1):3})
print("  Q0 model (Z4^2) c =", qQ0.gauss_c()[0], "dist", {str(k):v for k,v in sorted(qQ0.value_dist().items())})
print("  quotient dist:", {str(k):vals.count(k) for k in sorted(set(vals))})

# 4. A1 order 256 loss
gA1 = MG((2,2,8,8), (1,3,4,28), {})
print("\nA1:", gA1.mods, gA1.a, "nondeg", gA1.is_nondegenerate(), "c=", gA1.gauss_c()[0])
print("  dist:", {str(k):v for k,v in sorted(gA1.value_dist().items())})
K1gen = [(1,1,0,4)]
print("  K1 isotropic?", gA1.is_isotropic_subgroup(K1gen))
K1, K1p, reps1, vals1, ords1 = condensation(gA1, K1gen)
print("  |Q1|=%d Q1 c=%s orders=%s" % (len(reps1), gauss_c_list(vals1)[0], ords1))
print("  Q1 dist:", {str(k):vals1.count(k) for k in sorted(set(vals1))})
print("  equals A0 dist?", {str(k):vals1.count(k) for k in sorted(set(vals1))} == {str(k):v for k,v in sorted(gA0.value_dist().items())})

# check anti-isometries from paper
def check_map_gen(g, imgs, anti=False):
    # imgs: list of images of e_i as tuples
    for x in g.elem():
        sx = tuple(sum(x[t]*imgs[t][k] for t in range(g.r)) % g.mods[k] for k in range(g.r))
        v = g.q(sx); tgt = (-g.q(x)) % 1 if anti else g.q(x)
        if v != tgt: return False, x
    return True, None
print("\nAnti-isometries:")
# A0: sigma0: e1->(2,3), e2->(1,6)
print("  A0 sigma0 anti?", check_map_gen(gA0, [(2,3),(1,6)], anti=True)[0])
# Q0: tau(e1)=(1,2), tau(e2)=(2,3) on (Z4)^2
print("  Q0 tau anti?", check_map_gen(qQ0, [(1,2),(2,3)], anti=True)[0])
# A1: tau(e1)=e2, tau(e2)=e1, tau(e3)=3e4, tau(e4)=3e3
print("  A1 tau anti?", check_map_gen(gA1, [(0,1,0,0),(1,0,0,0),(0,0,0,3),(0,0,3,0)], anti=True)[0])
# A1: sigma given
sig = [(0,1,0,0),(1,0,4,4),(1,0,2,1),(1,0,3,2)]
print("  A1 sigma anti?", check_map_gen(gA1, sig, anti=True)[0])
# stabilises K1?
def stabilises(g, imgs, gen):
    return tuple(sum(gen[t]*imgs[t][k] for t in range(g.r)) % g.mods[k] for k in range(g.r)) in [tuple(0 for _ in range(g.r)), gen]
print("  A1 sigma stabilises K1?", stabilises(gA1, sig, (1,1,0,4)))
print("  A1 tau stabilises K1?", stabilises(gA1, [(0,1,0,0),(1,0,0,0),(0,0,0,3),(0,0,3,0)], (1,1,0,4)))
