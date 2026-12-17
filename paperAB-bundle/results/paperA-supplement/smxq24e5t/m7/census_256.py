"""Exact census of all finite metric groups of order 256 (2^8) and their tau.

Every finite quadratic 2-group is an orthogonal sum of Wall-Durfee blocks
C_r(t), E_r, F_r (Wall 1963; accepted reality.tex prop:blockcrit/classification).
We enumerate all block multisets of total exponent 8 (1309 multisets), deduplicate
by EXACT isometry search (qflib.isometry_search, integer/Fraction arithmetic),
and compute c, ell, boundary bit, s_min, tau, q_s, delta_m6 from exact block
arithmetic.  Also verifies that all invariants are constant across every block
decomposition of the same isometry class, and recomputes c by exact cyclotomic
Gauss sums for all 281 representatives.
"""
import json, collections, time
from fractions import Fraction
import qflib, cyc
from tau_lib import tau_formula, tau_from_smin, boundary_bit, chat, tau_qs_relation

e = 8
t0 = time.time()
opts = qflib.blocks_options_2(e)
ms = qflib.gen_block_multisets(e, opts)
print('block multisets total exponent %d: %d' % (e, len(ms)), flush=True)

# group by exact group type + order-value distribution (a cheap necessary invariant)
buckets = {}
forms = {}
for m in ms:
    g = qflib.MG.from_blocks(list(m))
    assert g.is_nondegenerate(), m
    forms[m] = g
    key = (g.mods, tuple(sorted(g.order_value_dist())))
    buckets.setdefault(key, []).append(m)
print('cheap buckets:', len(buckets), 'prep %.2fs' % (time.time() - t0), flush=True)

reps = []
rep_blocks = []
searches = 0
collapse_info = []
for bi, (key, items) in enumerate(sorted(buckets.items(),
                                        key=lambda kv: (-len(kv[1]), kv[0]))):
    t1 = time.time()
    local = []  # list of (rep_m, list_of_m)
    for m in items:
        g = forms[m]
        found = None
        for idx, (rm, members) in enumerate(local):
            searches += 1
            if qflib.isometry_search(g, forms[rm]) is not None:
                found = idx
                break
        if found is None:
            local.append((m, [m]))
        else:
            local[found][1].append(m)
    dt = time.time() - t1
    collapse_info.append(dict(mods=list(key[0]), bucket_size=len(items),
                              n_classes=len(local), seconds=round(dt, 2)))
    if len(local) != 1:
        print('WARNING bucket mods=%s size=%d collapses to %d' %
              (key[0], len(items), len(local)), flush=True)
    for rm, members in local:
        reps.append(forms[rm])
        rep_blocks.append((rm, members))
    if dt > 5:
        print('  bucket %d mods=%s size=%d time %.1fs elapsed %.1fs' %
              (bi, key[0], len(items), dt, time.time() - t0), flush=True)

print('dedupe done: %d classes, %d isometry searches, %.1fs' %
      (len(reps), searches, time.time() - t0), flush=True)
assert len(reps) == 281, len(reps)
# cache the dedupe (block multisets only) so later analysis does not need a rerun
import os
cache = dict(
    n_multisets=len(ms), n_buckets=len(buckets), searches=searches,
    rep_blocks=[[list(rm), [list(x) for x in members]] for rm, members in rep_blocks],
    collapse_info=collapse_info,
)
with open('order256_dedupe.json', 'w') as f:
    json.dump(cache, f)
print('wrote order256_dedupe.json', flush=True)

# invariants from each representative and consistency across all decompositions
classes = []
inconsistencies = []
gauss_mismatches = 0
for idx, (rm, members) in enumerate(rep_blocks):
    rel = tau_qs_relation(rm)
    eps, details = boundary_bit(rm)
    # consistency over all block decompositions in the bucket
    for m in members:
        r2 = tau_qs_relation(m)
        eps2, _ = boundary_bit(m)
        for field in ('c', 'ell', 'eps', 's_min', 'tau', 'q_s', 'delta_m6'):
            if rel[field] != r2[field]:
                inconsistencies.append((str(rm), str(m), field, rel[field], r2[field]))
        if eps2 != eps:
            inconsistencies.append((str(rm), str(m), 'eps', eps, eps2))
    # exact cyclotomic Gauss sum for every representative
    g = forms[rm]
    c_exact, S, Ncyc = cyc.gauss_c_list([g.q(x) for x in g.elem()], 1)
    if c_exact != rel['c']:
        gauss_mismatches += 1
        print('GAUSS MISMATCH', rm, c_exact, rel['c'])
    cls = dict(idx=idx, mods=list(g.mods), blocks=str(rm),
               n_decompositions=len(members),
               c=rel['c'], ell=rel['ell'], eps=rel['eps'],
               s_min=rel['s_min'], tau=rel['tau'], q_s=rel['q_s'],
               delta_m6=rel['delta_m6'], n_elements=g.size())
    classes.append(cls)

print('invariant inconsistencies across decompositions:', len(inconsistencies))
assert not inconsistencies
print('exact Gauss sum mismatches:', gauss_mismatches)
assert gauss_mismatches == 0

# distributions
tau_dist = collections.Counter(x['tau'] for x in classes)
c_dist = collections.Counter(x['c'] for x in classes)
gt = collections.Counter(tuple(x['mods']) for x in classes)
boundary = [x for x in classes if x['ell'] % 8 == x['c'] % 8 and x['eps'] == 0]
print('order 256: classes', len(classes))
print('tau distribution:', dict(sorted(tau_dist.items())))
print('c distribution:', dict(sorted(c_dist.items())))
print('# group types:', len(gt))
print('group type counts:', {('x'.join(map(str, k))): v for k, v in sorted(gt.items())})
print('boundary failures:', len(boundary))
for x in boundary:
    print('  ', x['blocks'], 'ell', x['ell'], 'c', x['c'], 'tau', x['tau'],
          's_min', x['s_min'])

# boundary bit check: for ell=8 c=0 all should have eps=1
ell8 = [x for x in classes if x['ell'] == 8]
print('ell=8 classes:', len(ell8), 'c values:', collections.Counter(x['c'] for x in ell8),
      'eps values:', collections.Counter(x['eps'] for x in ell8))

out = dict(order=256, n_multisets=len(ms), n_buckets=len(buckets),
           n_classes=len(classes), searches=searches,
           tau_distribution={str(k): v for k, v in sorted(tau_dist.items())},
           c_distribution={str(k): v for k, v in sorted(c_dist.items())},
           n_group_types=len(gt),
           group_types={'x'.join(map(str, k)): v for k, v in sorted(gt.items())},
           n_boundary_failures=len(boundary),
           boundary_failures=[dict(blocks=x['blocks'], ell=x['ell'], c=x['c'],
                                   tau=x['tau'], s_min=x['s_min']) for x in boundary],
           ell8_eps={str(k): v for k, v in
                     sorted(collections.Counter(x['eps'] for x in ell8).items())},
           inconsistencies=len(inconsistencies),
           gauss_mismatches=gauss_mismatches,
           classes=classes,
           collapse_info=collapse_info)
with open('cert_order256.json', 'w') as f:
    json.dump(out, f, indent=1, sort_keys=True)
print('wrote cert_order256.json, elapsed %.1fs' % (time.time() - t0))
