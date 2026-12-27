"""Exact cyclotomic (Z[zeta_N]) verification of Gauss phases.

1. Verifies the Wall-Durfee block formulas for c (reality.tex prop:blockcrit) on a
   catalogue containing every block used in the 523 census, order 256, order 243,
   and the explicit counterexamples (C_r r<=8, E/F r<=6, O(p,k,u) p^k<=243).
2. Recomputes c by direct exact Gauss sum for every one of the 523 accepted classes
   and compares with the additive block value.
All arithmetic is exact (Fractions and cyclotomic integers); no floating point.
"""
import json, itertools, time
from fractions import Fraction
from math import gcd
import qflib, cyc
from tau_lib import parse_classes_csv

CSV = ('/workspace/nucleus/work/projects/p-c6a1dcc3e5bb4da2af0a733bdeb9dfe5/'
       'repo/.ultramath/smxpx42rt/m6/tables/classes.csv')


def nonresidue(p):
    for a in range(2, p):
        if pow(a, (p - 1) // 2, p) == p - 1:
            return a
    raise ValueError(p)


def exact_c(blocks):
    g = qflib.MG.from_blocks(list(blocks))
    vals = [g.q(x) for x in g.elem()]
    c, S, N = cyc.gauss_c_list(vals, 1)
    return c, N, len(vals)


report = {'blocks_exact': [], 'mismatches': 0}
t0 = time.time()

# ---- 1. block catalogue
blocks_catalogue = []
for r in range(1, 9):
    ts = (1, 3) if r == 1 else (1, 3, 5, 7)
    for t in ts:
        blocks_catalogue.append(('C', r, t))
for r in range(1, 7):
    blocks_catalogue.append(('E', r))
    blocks_catalogue.append(('F', r))
# odd primes p^k <= 243
for p in [3, 5, 7, 11, 13]:
    k = 1
    while p ** k <= 243:
        nr = nonresidue(p)
        for u in (1, nr):
            blocks_catalogue.append(('U', p, k, u))
        k += 1

block_results = []
for bl in blocks_catalogue:
    c, N, ne = exact_c([bl])
    fc = qflib.block_c(bl)
    ok = (c == fc)
    if not ok:
        report['mismatches'] += 1
    block_results.append(dict(block=str(bl), exact_c=c, formula_c=fc,
                              order=ne, cyclotomic_N=N, ok=ok))
report['blocks_exact'] = block_results
report['n_blocks'] = len(block_results)
print('block catalogue: %d blocks, mismatches %d, time %.2fs' %
      (len(block_results), report['mismatches'], time.time() - t0))

# ---- 2. direct exact Gauss sum for all 523 classes
rows = parse_classes_csv(CSV)
cls_results = []
bad = 0
for r in rows:
    bl = r['blocks']
    if bl:
        c, N, ne = exact_c(bl)
        fc = qflib.blocks_c(bl) % 8
    else:
        c, N, ne, fc = 0, 8, 1, 0
    ok = (c == fc)
    if not ok:
        bad += 1
        print('GAUSS MISMATCH', r['N'], bl, c, fc)
    cls_results.append(dict(N=r['N'], blocks=str(bl), exact_c=c,
                           block_c=fc, order=ne, cyclotomic_N=N, ok=ok))
report['class_gauss'] = cls_results
report['n_class_gauss'] = len(cls_results)
report['class_gauss_mismatches'] = bad
report['mismatches'] += bad
print('523-class direct Gauss sums: mismatches %d, total time %.2fs' %
      (bad, time.time() - t0))

with open('cert_blocks_exact.json', 'w') as f:
    json.dump(report, f, indent=1, sort_keys=True)
print('wrote cert_blocks_exact.json; total mismatches', report['mismatches'])
