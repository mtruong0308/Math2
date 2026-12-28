"""Verify the closed formula and accepted 523-class census using exact block arithmetic.

Reads the accepted table .ultramath/smxpx42rt/m6/tables/classes.csv (read-only),
recomputes every invariant from the block decomposition with exact integer arithmetic,
and checks agreement with the accepted c, ell, boundary bit, s_min, s_indef, gap.
Writes cert_523.json and prints a reproducible log.
"""
import json, collections, sys
from fractions import Fraction
import qflib
from tau_lib import (parse_classes_csv, tau_from_smin, tau_formula, boundary_bit,
                     chat, tau_qs_relation)

CSV = ('/workspace/nucleus/work/projects/p-c6a1dcc3e5bb4da2af0a733bdeb9dfe5/'
       'repo/.ultramath/smxpx42rt/m6/tables/classes.csv')

rows = parse_classes_csv(CSV)
print('parsed', len(rows), 'accepted classes')
assert len(rows) == 523

# ---- verify each class from its blocks
bad = 0
recs = []
for r in rows:
    bl = r['blocks']
    N = qflib.blocks_order(bl) if bl else 1
    c = qflib.blocks_c(bl) if bl else 0
    lens = qflib.blocks_lengths(bl) if bl else {}
    ell = max(lens.values()) if lens else 0
    eps, details = boundary_bit(bl)
    s = qflib.s_min_from_blocks(bl)
    # accepted s_indef: qflib formula for N=1 gives 2 (accepted table has 2)
    si = qflib.s_indef_from_blocks(bl)
    tau = 0 if N == 1 else tau_from_smin(s, c)
    tau2 = tau_formula(bl)
    rel = tau_qs_relation(bl)
    checks = [N == r['N'], c == r['c'], ell == r['ell'], s == r['s_min'],
              si == r['s_indef'], s - si == r['gap'], tau == tau2,
              rel['tau'] == tau]
    # accepted eps_def column: '1'/'0' or (for trivial) '1'
    if r['eps_def'] not in ('NA',):
        checks.append(eps == int(r['eps_def']))
    if not all(checks):
        bad += 1
        print('MISMATCH', r, 'recomputed', N, c, ell, eps, s, si, tau, checks)
    recs.append(dict(N=N, c=c, ell=ell, eps=eps, s_min=s, s_indef=si,
                     tau=tau, q_s=rel['q_s'], delta_m6=rel['delta_m6'],
                     gap=s - si, blocks=bl, mods=r['mods']))
print('mismatches:', bad)
assert bad == 0

# ---- distributions
by_order = collections.defaultdict(lambda: collections.Counter())
tau_dist = collections.Counter()
eps_fail = []
for x in recs:
    by_order[x['N']][x['tau']] += 1
    tau_dist[x['tau']] += 1
    if x['N'] > 1 and x['ell'] % 8 == x['c'] % 8 and x['eps'] == 0:
        eps_fail.append(x)
print('\nN-classes and tau distribution:')
for N in sorted(by_order):
    print('N=%4d  count=%3d  tau=%s' % (N, sum(by_order[N].values()),
                                        dict(sorted(by_order[N].items()))))
print('\nboundary-failure classes (s_min = r_0 + 8), count =', len(eps_fail))
for x in eps_fail:
    print('  N=%3d ell=%d c=%d tau=%d s_min=%d blocks=%s' %
          (x['N'], x['ell'], x['c'], x['tau'], x['s_min'], x['blocks']))

# distribution of tau over all 523
print('\ntotal tau distribution:', dict(sorted(tau_dist.items())))
print('tau=0 count:', tau_dist[0], ' tau>=1 count:', sum(v for k, v in tau_dist.items() if k >= 1))

# ---- formula table F0(b,c,eps) := tau - floor(ell/8) observed
table = collections.defaultdict(set)
for x in recs:
    if x['N'] == 1:
        continue
    a, b = divmod(x['ell'], 8)
    cb = x['c'] % 8
    F0 = x['tau'] - a
    table[(b, cb, x['eps'])].add(F0)
print('\nobserved F0 = tau - floor(ell/8) values:')
for k in sorted(table):
    print('  (b,cbar,eps)=%s -> %s' % (k, sorted(table[k])))
assert all(len(v) == 1 for v in table.values())

# ---- counterexample searches on the 523 classes
def group_type(mods):
    return mods

pairs = {}
# same (N,c,ell) different tau
groups = collections.defaultdict(list)
for i, x in enumerate(recs):
    if x['N'] == 1: continue
    groups[(x['N'], x['c'], x['ell'])].append(i)
ex1 = []
for k, ids in groups.items():
    taus = {recs[i]['tau'] for i in ids}
    if len(taus) > 1:
        ex1.append((k, ids, sorted(taus)))
print('\n# cells (N,c,ell) with >1 tau value:', len(ex1))
for k, ids, taus in sorted(ex1)[:10]:
    print('  cell', k, 'taus', taus)
    for i in ids[:4]:
        print('    ', recs[i]['blocks'], 'tau', recs[i]['tau'], 's_min', recs[i]['s_min'])

# same (N, group type, c) different tau
groups2 = collections.defaultdict(list)
for i, x in enumerate(recs):
    if x['N'] == 1: continue
    groups2[(x['N'], x['mods'], x['c'])].append(i)
ex2 = []
for k, ids in groups2.items():
    taus = {recs[i]['tau'] for i in ids}
    if len(taus) > 1:
        ex2.append((k, ids, sorted(taus)))
print('\n# cells (N, group type, c) with >1 tau value:', len(ex2))
for k, ids, taus in sorted(ex2)[:20]:
    print('  cell', k, 'taus', taus)
    for i in ids[:4]:
        print('    ', recs[i]['blocks'], 'tau', recs[i]['tau'], 's_min', recs[i]['s_min'])

# same (N, group type, c, ell) different tau
groups3 = collections.defaultdict(list)
for i, x in enumerate(recs):
    if x['N'] == 1: continue
    groups3[(x['N'], x['mods'], x['c'], x['ell'])].append(i)
ex3 = []
for k, ids in groups3.items():
    taus = {recs[i]['tau'] for i in ids}
    if len(taus) > 1:
        ex3.append((k, ids, sorted(taus)))
print('\n# cells (N, group type, c, ell) with >1 tau value:', len(ex3))
for k, ids, taus in sorted(ex3)[:20]:
    print('  cell', k, 'taus', taus)

# same (N,c) different tau
groups4 = collections.defaultdict(list)
for i, x in enumerate(recs):
    if x['N'] == 1: continue
    groups4[(x['N'], x['c'])].append(i)
ex4 = [(k, sorted({recs[i]['tau'] for i in ids})) for k, ids in groups4.items()
       if len({recs[i]['tau'] for i in ids}) > 1]
print('\n# cells (N,c) with >1 tau value:', len(ex4), 'of', len(groups4))

# same (c, ell) different tau
groups5 = collections.defaultdict(list)
for i, x in enumerate(recs):
    if x['N'] == 1: continue
    groups5[(x['c'], x['ell'])].append(i)
ex5 = [(k, sorted({recs[i]['tau'] for i in ids})) for k, ids in groups5.items()
       if len({recs[i]['tau'] for i in ids}) > 1]
print('# cells (c,ell) with >1 tau value:', len(ex5), 'of', len(groups5))

# ---- write JSON certificate (no sets/tuples keys issues)
out = {
  'source_csv': CSV,
  'n_classes': len(recs),
  'mismatches': bad,
  'by_order': {str(N): {str(t): v for t, v in sorted(by_order[N].items())}
               for N in sorted(by_order)},
  'tau_distribution': {str(k): v for k, v in sorted(tau_dist.items())},
  'boundary_failures': [
      dict(N=x['N'], ell=x['ell'], c=x['c'], tau=x['tau'], s_min=x['s_min'],
           blocks=str(x['blocks'])) for x in eps_fail],
  'F0_table': {'%d,%d,%d' % k: sorted(v)[0] for k, v in table.items()},
  'cells_diff_tau': {
      'N_c_ell': len(ex1),
      'N_grouptype_c': len(ex2),
      'N_grouptype_c_ell': len(ex3),
      'N_c': len(ex4),
      'c_ell': len(ex5),
  },
  'examples_same_N_grouptype_c_diff_tau': [
      {'cell': str(k), 'taus': taus,
       'members': [{'blocks': str(recs[i]['blocks']), 'tau': recs[i]['tau'],
                    's_min': recs[i]['s_min'], 'ell': recs[i]['ell'],
                    'c': recs[i]['c']} for i in ids[:6]]}
      for k, ids, taus in sorted(ex2)[:20]],
}
with open('cert_523.json', 'w') as f:
    json.dump(out, f, indent=1, sort_keys=True)
print('\nwrote cert_523.json')
