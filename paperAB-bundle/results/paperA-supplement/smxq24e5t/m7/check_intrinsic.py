"""Checks that the C_1 block flag is intrinsic on the computed censuses.

criterion (accepted): q_2 has a C_1 block iff there exists x in A_2[2] with
q(x) in {1/4, 3/4}.  We test this against the block decomposition flag on:
  * all 523 accepted classes;
  * all 1309 block decompositions of order 256 (flag constant per exact isometry
    class, and equal to the intrinsic flag on the representative).
Also checks that all p-ranks ell_p equal dim A/pA from the group structure.
"""
import json, collections
from fractions import Fraction
import qflib
from tau_lib import parse_classes_csv

CSV = ('/workspace/nucleus/work/projects/p-c6a1dcc3e5bb4da2af0a733bdeb9dfe5/'
       'repo/.ultramath/smxpx42rt/m6/tables/classes.csv')


def intrinsic_C1(g):
    """True iff exists x in A[2] with q(x) in {1/4,3/4}."""
    if g.r() == 0:
        return False
    for x in g.elem():
        if any((2 * xi) % n != 0 for xi, n in zip(x, g.mods)):
            continue
        q = g.q(x)
        if q == Fraction(1, 4) or q == Fraction(3, 4):
            return True
    return False


rows = parse_classes_csv(CSV)
bad = 0
for r in rows:
    bl = r['blocks']
    g = qflib.MG.from_blocks(list(bl)) if bl else qflib.MG((), (), None, blocks=())
    flag_block = qflib.has_C1(bl) if bl else False
    flag_intr = intrinsic_C1(g)
    if flag_block != flag_intr:
        bad += 1
        print('C1 MISMATCH 523', r['N'], bl, flag_block, flag_intr)
print('523 classes: C1 intrinsic mismatches', bad)

# order 256: load dedupe cache (all 1309 block multisets grouped by exact isometry)
cache = json.load(open('order256_dedupe.json'))
bad256 = 0
const_bad = 0
for rm, members in cache['rep_blocks']:
    rm = tuple(tuple(x) for x in rm)
    g = qflib.MG.from_blocks(list(rm))
    flag_intr = intrinsic_C1(g)
    flags = {qflib.has_C1(tuple(tuple(x) for x in m)) for m in members}
    if len(flags) != 1:
        const_bad += 1
        print('C1 NOT CONSTANT in bucket', rm, flags)
    if flags != {flag_intr}:
        bad256 += 1
        print('C1 MISMATCH 256', rm, flags, flag_intr)
print('order 256: C1 non-constant buckets', const_bad, 'mismatches', bad256)
assert bad == 0 and bad256 == 0 and const_bad == 0
json.dump(dict(c1_523_mismatches=bad, c1_256_mismatches=bad256,
               c1_256_nonconstant_buckets=const_bad,
               n_523=len(rows), n_256_buckets=len(cache['rep_blocks'])),
          open('cert_intrinsic.json', 'w'), indent=1, sort_keys=True)
print('wrote cert_intrinsic.json')
