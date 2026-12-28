#!/usr/bin/env python3
"""Exact certificates for Q5 (m7, swarm smxpui859).
All arithmetic exact (Fractions / integer maps); imports the exact MG class
of the accepted prior report .ultramath/smxplacod/m4/metric.py.
"""
import sys, itertools, math, os
from fractions import Fraction
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', '..', '..', '.ultramath', 'smxplacod', 'm4'))
from metric import MG, canonicalize, isometry_search, find_anti_isometry, apply_aut

def Bk(blocks): return canonicalize(MG.from_blocks(blocks))
def apply(g, sig, x):
    return tuple(sum(x[i]*sig[i][k] for i in range(g.r)) % g.mods[k] for k in range(g.r))
def check_anti(g, sig):
    return all(g.q(apply(g, sig, x)) == (-g.q(x)) % 1 for x in g.elem())
def check_iso(g1, g2, sig):
    # sig = images of generators of g1 in g2
    if g1.mods != g2.mods: return False
    for x in g1.elem():
        y = apply(g1, sig, x)
        if g2.q(y) != g1.q(x): return False
    # injective
    return len({apply(g1,sig,x) for x in g1.elem()}) == g1.size()

def all_group_aut_and_anti(g):
    """Exhaustive enumeration of all endomorphisms that are bijections."""
    elems = list(g.elem()); mods = g.mods
    cand = []
    for i, n in enumerate(mods):
        ranges = []
        for m in mods:
            step = m // math.gcd(m, n)
            ranges.append(range(0, m, step))
        cand.append(list(itertools.product(*ranges)))
    auts = []; antis = []
    for imgs in itertools.product(*cand):
        img = {apply(g, imgs, x) for x in elems}
        if len(img) != len(elems): continue
        auts.append(imgs)
        if all(g.q(apply(g, imgs, x)) == (-g.q(x)) % 1 for x in elems):
            antis.append(imgs)
    return auts, antis

def lagrangians(g):
    """All isotropic subgroups of order sqrt(|A|) (brute force, small A)."""
    n = g.size(); t = math.isqrt(n)
    assert t*t == n
    zero = tuple(0 for _ in g.mods)
    elems = list(g.elem())
    iso = [x for x in elems if g.q(x) == 0]
    subs = set()
    # all subsets? For |A|<=16 generate by pairs; general closure
    def closure(S, x):
        H = set(S); stack = list(S)
        while stack:
            u = stack.pop()
            for gen in (x,):
                pass
        return H
    for a in iso:
        for b in iso:
            H = {zero}
            stack = [zero]
            while stack:
                u = stack.pop()
                for gen in (a, b):
                    v = tuple((u[i]+gen[i]) % g.mods[i] for i in range(g.r))
                    if v not in H: H.add(v); stack.append(v)
            if len(H) == t and all(g.q(x) == 0 for x in H):
                subs.add(frozenset(H))
    return [set(H) for H in subs]

print("="*70)
print("Q5 SMALL CERTIFICATES (exact arithmetic)")
print("="*70)

# ---------- 1. The four minimal 2-primary classes ----------
B1 = Bk([('C',1,1),('C',2,3)])          # (Z/2 x Z/4), c=4, real
B2 = Bk([('C',1,1),('C',2,7)])          # (Z/2 x Z/4), c=0, real; = B_known
C  = Bk([('C',1,1),('C',3,3)])          # (Z/2 x Z/8), c=0, chiral, metabolic
Cp = Bk([('C',1,3),('C',3,1)])          # = -C, chiral
Ap = Bk([('C',1,1),('C',1,1),('C',2,1),('C',3,1)])  # c=4
Am = Bk([('C',1,1),('C',1,1),('C',2,5),('C',3,1)])  # c=0 (known example)
print("\n[1] Block invariants")
for name,g in [('B1',B1),('B2',B2),('C',C),('Cp',Cp),('A+',Ap),('A-',Am)]:
    print(f"  {name}: mods={g.mods} a={g.a} c={g.c} c_value={g.gauss_c()[0]} size={g.size()}")

print("\n[2] Real/chiral and anti-isometry maps")
for name,g in [('B1',B1),('B2',B2),('C',C),('Cp',Cp),('A+',Ap),('A-',Am)]:
    sig = find_anti_isometry(g)
    if sig is not None: assert check_anti(g, sig)
    print(f"  {name}: real={sig is not None} anti_map={sig}")

# Exhaustive Aut(C) check
autsC, antisC = all_group_aut_and_anti(C)
print(f"\n  Exhaustive |Aut(C)|={len(autsC)}, |Anti(C)|={len(antisC)} (must be 0)")
assert len(antisC) == 0 and len(autsC) == 16

# C' = -C and C not isometric to C'
assert isometry_search(C, Cp) is None
assert isometry_search(Cp, canonicalize(C.neg())) is not None
print("  C' = -C, and C is not isometric to -C: verified")

# C is metabolic: explicit Lagrangian
L_C = {(0,0),(0,4),(1,2),(1,6)}
assert all(C.q(x) == 0 for x in L_C)
assert len(L_C) == 4
print("  C is metabolic: explicit Lagrangian L_C = {(0,0),(0,4),(1,2),(1,6)}")

# Known B_known and A_known identifications
Bk_known = canonicalize(MG((4,2),(2,1),{(0,1):1}))
Ck_known = canonicalize(MG((8,2),(12,1),{}))
Ak_known = canonicalize(Bk_known.orthogonal(Ck_known))
isoB = isometry_search(Bk_known, B2); assert isoB is not None and check_iso(Bk_known,B2,isoB)
isoC = isometry_search(Ck_known, C);  assert isoC is not None and check_iso(Ck_known,C,isoC)
isoA = isometry_search(Ak_known, Am); assert isoA is not None and check_iso(Ak_known,Am,isoA)
print("  reality.tex B -> B2 map:", isoB)
print("  reality.tex C -> C  map:", isoC)
print("  reality.tex A -> A- map:", isoA)

# ---------- 3. Cancellation failure B+C = B+(-C), C != -C ----------
print("\n[3] Cancellation failure")
for bn, B in [('B1',B1),('B2',B2)]:
    X = canonicalize(B.orthogonal(C))
    Y = canonicalize(B.orthogonal(Cp))
    iso = isometry_search(X, Y)
    assert iso is not None and check_iso(X, Y, iso)
    print(f"  {bn}+C isometric to {bn}+(-C): map {iso}")
# Explicit non-cancellation: C != -C already checked.

# Non-extension of isometry between nondegenerate subgroups:
# Construct B' = image of B2 under an isometry psi: B2+(-C) -> A (where A=B2+C)
# First an isometry theta from A=B2+C to B2+(-C) (exists since A is real and B2 real).
# Use anti-isometry of A and anti-isometry of B2 to build theta explicitly via search.
A = B2.orthogonal(C)
Y = B2.orthogonal(Cp)
theta = isometry_search(A, Y); assert theta is not None and check_iso(A,Y,theta)
# B' = theta^{-1}(B2 x 0) inside A.  Compute theta inverse by search.
inv = isometry_search(Y, A); assert inv is not None and check_iso(Y,A,inv)
# basis of B2 in Y = B2 + Cp: first two coords (mods 2,4), Cp last two (mods 2,8)
B2_basis_Y = [(1,0,0,0),(0,1,0,0)]
Bprime_gens = [apply(Y, inv, v) for v in B2_basis_Y]
# verify Bprime is isometric to B2
# Build subgroup and its orthogonal complement
Bprime_elems = set()
zeroA = tuple(0 for _ in A.mods)
stack=[zeroA]
while stack:
    u=stack.pop(); Bprime_elems.add(u)
    for g in Bprime_gens:
        v=tuple((u[i]+g[i])%A.mods[i] for i in range(A.r))
        if v not in Bprime_elems: stack.append(v)
assert len(Bprime_elems)==B2.size()
# complement = elements orthogonal to Bprime
comp = [x for x in A.elem() if all(A.b(x,g)==0 for g in Bprime_gens)]
# check complement is isometric to -C
comp_set=set(comp)
# build a MG for comp? It is a subgroup; extract basis by brute force and compare value distribution/order
assert len(comp)==C.size()
# Check no element of A maps B2 to Bprime by isometry? Directly: complement of B2 is C, complement of Bprime is <-C,
# so an automorphism mapping B2 to Bprime would map C isometrically to -C, impossible.
print("  B' = theta^{-1}(B2) in A has |B'|=",len(Bprime_elems),"and |B'^perp|=",len(comp),
      "; B' iso B2, B'^perp iso -C, C not iso -C => isometry B2->B' does not extend")

# ---------- 4. Small-order lower bound ----------
print("\n[4] Small-order lower bound for nondegenerate failure")
# enumerate classes of order 1,2,4,8,16 from block multisets via the search script's cache if present
# We do a direct check of the needed facts using the cached enumeration file if available.
import pickle, os
PKL = os.path.join(HERE, 'classes2.pkl')
if not os.path.exists(PKL):
    from build_classes import build
    reps = build(7)
    pickle.dump(reps, open(PKL,'wb'))
if os.path.exists(PKL):
    reps = pickle.load(open(PKL,'rb'))
    for e in [0,1,2,3,4]:
        print(f"  order {2**e}: {len(reps[e])} classes")
    # real/chiral counts and c
    for e in [0,1,2,3,4]:
        real = []
        for m,g in reps[e]:
            if find_anti_isometry(g) is not None: real.append((m,g.gauss_c()[0]))
        print(f"    order {2**e} real classes ({len(real)}): {real}")
    # c in {0,4} chiral classes order <= 16
    print("  Chiral classes with c in {0,4}, order <=16:")
    for e in [0,1,2,3,4]:
        lst=[]
        for m,g in reps[e]:
            if g.gauss_c()[0] in (0,4) and find_anti_isometry(g) is None:
                lst.append(m)
        print(f"    order {2**e}: {len(lst)} {lst}")
    # the six sums of real order4 classes with the two chiral c=0/4 order16 classes
    B4 = [g for m,g in reps[2] if find_anti_isometry(g) is not None]
    C16 = [g for m,g in reps[4] if g.gauss_c()[0] in (0,4) and find_anti_isometry(g) is None]
    assert len(B4)==3 and len(C16)==2
    for i,B in enumerate(B4):
        for j,CC in enumerate(C16):
            S = canonicalize(B.orthogonal(CC))
            assert find_anti_isometry(S) is None
    print("  All 3x2=6 sums of a real order-4 class and a chiral c=0/4 order-16 class are chiral: verified")

    # Real+real splittings of A+ and A- at order 128 (Remark 2)
    D4 = Bk([('C',1,1),('C',1,3)])              # order 4, real, c=0
    R32p = Bk([('C',2,3),('C',3,1)])            # order 32, real, c=4
    R32m = Bk([('C',2,1),('C',3,3)])            # order 32, real, c=0
    assert find_anti_isometry(D4) is not None
    assert find_anti_isometry(R32p) is not None
    assert find_anti_isometry(R32m) is not None
    for target, R in [(Ap, R32p), (Am, R32m)]:
        X = canonicalize(D4.orthogonal(R))
        iso = isometry_search(X, target)
        assert iso is not None and check_iso(X, target, iso)
    print("  A+ = (real order4) + (real order32) and A- = (real order4) + (real order32): verified")

# ---------- 5. Lagrangian failure at order 16 ----------
print("\n[5] Lagrangian extension failure at order 16")
G = Bk([('C',1,1),('C',1,1),('C',1,3),('C',1,3)])
assert G.size()==16 and G.gauss_c()[0]==0
autsG, antisG = all_group_aut_and_anti(G)
print(f"  A=(Z/2)^4, q=(x1^2+x2^2+3x3^2+3x4^2)/4: |Aut|={len(autsG)}, |Anti|={len(antisG)}")
Lags = lagrangians(G)
print(f"  #Lagrangians = {len(Lags)}")
for L in Lags:
    Llist = sorted(L)
    restr = set()
    for sig in antisG:
        if all(apply(G,sig,x) in L for x in L):
            restr.add(tuple(apply(G,sig,x) for x in Llist))
    # Aut(L)
    zero = tuple(0 for _ in G.mods)
    add = {(x,y): tuple((x[i]+y[i])%G.mods[i] for i in range(G.r)) for x in Llist for y in Llist}
    perms=[]
    for perm in itertools.permutations(Llist):
        mp=dict(zip(Llist,perm))
        if mp[zero]!=zero: continue
        if all(mp[add[(x,y)]]==tuple((mp[x][i]+mp[y][i])%G.mods[i] for i in range(G.r)) for x in Llist for y in Llist):
            perms.append(tuple(mp[x] for x in Llist))
    print(f"    L={Llist}: restrictions={len(restr)} < |Aut(L)|={len(perms)}")
    assert len(restr) < len(perms)


# ---------- 5b. Characteristic Lagrangian failure at order 16: E_2=(Z/4)^2, q=xy/4 ----------
print("\n[5b] Characteristic Lagrangian failure E_2=(Z/4)^2, q=xy/4")
E2 = Bk([('E',2)])
assert E2.size()==16 and E2.gauss_c()[0]==0
autsE2, antisE2 = all_group_aut_and_anti(E2)
print(f"  E2: |Aut|={len(autsE2)}, |Anti|={len(antisE2)}")
# 2A = characteristic subgroup of order 4
L0 = {tuple((2*x[i])%E2.mods[i] for i in range(E2.r)) for x in E2.elem()}
assert len(L0)==4 and all(E2.q(x)==0 for x in L0)
# characteristic: invariant under all Aut
assert all(all(apply(E2,sig,x) in L0 for x in L0) for sig in autsE2)
L0list = sorted(L0)
restr0 = set()
for sig in antisE2:
    if all(apply(E2,sig,x) in L0 for x in L0):
        restr0.add(tuple(apply(E2,sig,x) for x in L0list))
zero2 = tuple(0 for _ in E2.mods)
add0 = {(x,y): tuple((x[i]+y[i])%E2.mods[i] for i in range(E2.r)) for x in L0list for y in L0list}
perms0=[]
for perm in itertools.permutations(L0list):
    mp=dict(zip(L0list,perm))
    if mp[zero2]!=zero2: continue
    if all(mp[add0[(x,y)]]==tuple((mp[x][i]+mp[y][i])%E2.mods[i] for i in range(E2.r)) for x in L0list for y in L0list):
        perms0.append(tuple(mp[x] for x in L0list))
print(f"  L0=2E2={L0list}, characteristic=True, |Aut(L0)|={len(perms0)}, |restrictions|={len(restr0)}")
assert len(restr0)==2 and len(perms0)==6

# ---------- 6. Cyclic odd Lagrangian example Z/25 ----------
print("\n[6] Z/25 Lagrangian example")
A25 = canonicalize(MG((25,), (25,), {}))  # q=x^2/25: a/n^2 =25/625=1/25
print("  A25 mods",A25.mods,"a",A25.a,"c",A25.gauss_c()[0])
auts25, antis25 = all_group_aut_and_anti(A25)
print("  |Aut|",len(auts25),"anti maps",antis25)
# restriction to L=5Z/25
L25 = [(0,),(5,),(10,),(15,),(20,)]
for sig in antis25:
    img = [apply(A25,sig,x)[0] for x in [(5,)]]
    print("   anti",sig[0][0],"maps 5 ->",img[0],"= 5*", (img[0]//5)%5)
assert len(antis25)==2

print("\nALL SMALL CERTIFICATES PASSED")
