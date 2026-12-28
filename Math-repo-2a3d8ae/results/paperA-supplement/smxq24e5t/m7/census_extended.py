"""Extended exact census: further orders and primary decompositions.

Primary isometry classes:
  * 2^e, e<=7: extracted from the accepted 523-class table (block decompositions,
    exact isometry classes per accepted census, cross-checked against accepted counts);
  * 2^8: the 281 exact classes certified in cert_order256.json (dedupe by exact
    isometry search);
  * odd p^e: qflib.enumerate_odd(p,e) (exhaustive diagonal forms, exact isometry
    dedupe), including p=3,e=5 (order 243).
A finite quadratic module is the orthogonal sum of its p-primary parts and its
isometry class is exactly the tuple of p-primary isometry classes (proved in report).
All invariants are computed exactly from blocks; c is also recomputed by direct
cyclotomic Gauss sums for every enumerated class.
"""
import json, collections, itertools, time
from fractions import Fraction
import qflib, cyc
from tau_lib import parse_classes_csv, tau_qs_relation, boundary_bit

CSV = ('/workspace/nucleus/work/projects/p-c6a1dcc3e5bb4da2af0a733bdeb9dfe5/'
       'repo/.ultramath/smxpx42rt/m6/tables/classes.csv')
t0 = time.time()

rows = parse_classes_csv(CSV)

# ---- primary 2-power class block lists
two = {0: [()]}
for r in rows:
    N = r['N']
    if N in (2, 4, 8, 16, 32, 64, 128):
        e = N.bit_length() - 1
        two.setdefault(e, []).append(r['blocks'])
for e in sorted(two):
    print('2^%d: %d classes (from accepted table)' % (e, len(two[e])))
assert [len(two[e]) for e in range(8)] == [1, 2, 9, 12, 30, 48, 99, 150]
# order 256 from certificate
c256 = json.load(open('cert_order256.json'))
two[8] = [eval(x['blocks'], {'__builtins__': {}}, {}) for x in c256['classes']]
print('2^8: %d classes (cert_order256.json)' % len(two[8]))
assert len(two[8]) == 281

# ---- odd primary classes (exact isometry dedupe via qflib.enumerate_odd)
odd_cache = {}
def odd_classes(p, e):
    key = (p, e)
    if key not in odd_cache:
        reps, rblocks = qflib.enumerate_odd(p, e)
        # use one block decomposition per exact isometry class
        blocks = [rb[0] for rb in rblocks]
        assert len(blocks) == len(reps)
        odd_cache[key] = blocks
    return odd_cache[key]

# sanity counts
for (p, e), expected in [((2, 0), 1), ((3, 1), 2), ((3, 2), 4), ((3, 3), 8),
                         ((3, 4), 14), ((3, 5), 24), ((5, 2), 4), ((5, 3), 8),
                         ((7, 2), 4), ((11, 2), 4)]:
    if p == 2:
        continue
    got = len(odd_classes(p, e))
    print('odd %d^%d: %d classes' % (p, e, got))
    assert got == expected, (p, e, got, expected)

# verify accepted odd classes at orders 9,27,81 are covered by our primary lists
for N, pe in [(9, (3, 2)), (27, (3, 3)), (81, (3, 4))]:
    acc = [r['blocks'] for r in rows if r['N'] == N]
    assert len(acc) == len(odd_classes(*pe))

# ---- mixed orders
def factor(N):
    fac = []
    n = N; p = 2
    while p * p <= n:
        if n % p == 0:
            e = 0
            while n % p == 0:
                n //= p; e += 1
            fac.append((p, e))
        p += 1 if p == 2 else 2
    if n > 1:
        fac.append((n, 1))
    return fac

def classes_of_order(N):
    fac = factor(N)
    lists = []
    for p, e in fac:
        if p == 2:
            lists.append(two[e])
        else:
            lists.append(odd_classes(p, e))
    out = []
    for combo in itertools.product(*lists):
        blocks = []
        for bl in combo:
            blocks.extend(bl)
        out.append(tuple(blocks))
    return out

orders = [36, 48, 49, 72, 81, 96, 100, 108, 121, 125, 144, 162, 200, 216, 225, 243, 324, 400, 486]
# also check orders <=32 and 64,81,128 reproduce accepted counts
check_accepted = list(range(1, 33)) + [64, 81, 128]

summary = {}
all_dist = collections.Counter()
for N in check_accepted:
    cl = classes_of_order(N)
    acc = [r for r in rows if r['N'] == N]
    assert len(cl) == len(acc), (N, len(cl), len(acc))
print('reproduced accepted class counts for orders <=32, 64, 81, 128')

for N in orders + [256]:
    cl = classes_of_order(N)
    tau_dist = collections.Counter()
    bd = []
    gauss_bad = 0
    for bl in cl:
        rel = tau_qs_relation(bl)
        tau_dist[rel['tau']] += 1
        all_dist[rel['tau']] += 1
        eps, det = boundary_bit(bl)
        if rel['N'] > 1 and rel['ell'] % 8 == rel['c'] % 8 and eps == 0:
            bd.append(dict(blocks=str(bl), ell=rel['ell'], c=rel['c'],
                           tau=rel['tau'], s_min=rel['s_min']))
        # exact Gauss sum check for orders <= 512
        if N <= 512:
            g = qflib.MG.from_blocks(list(bl))
            c_exact, S, Ncyc = cyc.gauss_c_list([g.q(x) for x in g.elem()], 1)
            if c_exact != rel['c']:
                gauss_bad += 1
                print('GAUSS MISMATCH', N, bl, c_exact, rel['c'])
    summary[str(N)] = dict(n_classes=len(cl),
                           tau_distribution={str(k): v for k, v in sorted(tau_dist.items())},
                           n_boundary_failures=len(bd),
                           boundary_failures=bd,
                           gauss_mismatches=gauss_bad)
    print('N=%4d classes=%3d tau=%s boundary=%d gauss_bad=%d' %
          (N, len(cl), dict(sorted(tau_dist.items())), len(bd), gauss_bad), flush=True)

out = dict(summary=summary, total_tau_distribution={str(k): v for k, v in sorted(all_dist.items())},
           elapsed_s=round(time.time() - t0, 2))
with open('cert_extended.json', 'w') as f:
    json.dump(out, f, indent=1, sort_keys=True)
print('total tau distribution over extended orders:', dict(sorted(all_dist.items())))
print('wrote cert_extended.json, elapsed %.1fs' % (time.time() - t0))
