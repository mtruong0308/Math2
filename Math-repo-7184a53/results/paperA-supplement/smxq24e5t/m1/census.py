"""Exact census of finite metric groups of orders 1..32,64,81,128.

Uses qflib.py (copy of the exact finite-metric-group library from accepted report
smxpx42rt/m6, itself based on m3/accepted record).  Every finite quadratic form
is represented by an integer block decomposition; all arithmetic is exact
(Fractions/integers).  Deduplication inside each primary order is by exact
isometry_search (not by value distributions).

Outputs census.pkl and census.json.
"""
import sys, os, json, pickle, time, math, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from qflib import (MG, blocks_c, blocks_order, blocks_lengths, boundary_conditions,
                   s_min_from_blocks, all_classes, isometry_search, has_C1,
                   U2_of_blocks, primary_classes, enumerate_2power, enumerate_odd)

ORDERS = list(range(1,33)) + [64, 81, 128]

def chat(c):
    """Minimal positive representative c_hat: Z/8 -> {1,...,8}."""
    c %= 8
    return c if c != 0 else 8

def F_formula(ell, c, eps):
    """Closed formula tau = floor((ell-chat(c))/8)+1-[ell=c mod8]*eps."""
    c %= 8
    return math.floor((ell - chat(c))/8) + 1 - (1 if ell % 8 == c else 0) * int(eps)

def tau_of(blocks):
    N = blocks_order(blocks)
    if N == 1:
        return 0
    c = blocks_c(blocks)
    s = s_min_from_blocks(blocks)
    assert (s - chat(c)) % 8 == 0
    return (s - chat(c)) // 8

def main():
    t0 = time.time()
    rows = []
    raw_counts = {}
    # record raw block multisets vs isometry classes for each primary order used
    for N in ORDERS:
        t1 = time.time()
        cls = all_classes(N)
        # all_classes returns primary reps combined; distinct global isometry classes
        for g in cls:
            blocks = g.blocks
            c = blocks_c(blocks)
            lens = blocks_lengths(blocks)
            ell = max(lens.values()) if lens else 0
            eps, details = boundary_conditions(blocks, sign=1)
            s = s_min_from_blocks(blocks)
            if N == 1:
                tau = 0; F = 0
            else:
                tau = (s - chat(c)) // 8
                F = F_formula(ell, c, eps)
            assert tau == F, (N, blocks, tau, F)
            assert s % 8 == c % 8
            rows.append({
                'N': N,
                'mods': list(g.mods),
                'a': list(g.a),
                'c_ab': [[list(k), v] for k, v in g.c.items()],
                'blocks': [list(b) for b in (blocks or [])],
                'c': c, 'ell': ell, 'lengths': {str(p): e for p, e in sorted(lens.items())},
                'eps_def': int(bool(eps)),
                's_min': s, 'tau': tau, 'F': F,
                'boundary_details': [[str(x) for x in d] for d in details],
            })
        print(f"order {N:4d}: {len(cls):4d} classes  ({time.time()-t1:.2f}s)", flush=True)
    # distributions
    byN = collections.Counter(r['N'] for r in rows)
    tau_by_N = collections.defaultdict(collections.Counter)
    tau_dist = collections.Counter()
    bfail = 0; bfail_tau1 = 0; tau1_nonbfail = 0
    for r in rows:
        tau_dist[r['tau']] += 1
        tau_by_N[r['N']][r['tau']] += 1
        if r['N'] > 1 and r['ell'] % 8 == r['c'] % 8 and r['eps_def'] == 0:
            bfail += 1
            if r['tau'] == 1: bfail_tau1 += 1
        elif r['tau'] == 1:
            tau1_nonbfail += 1
    summary = {
        'total': len(rows),
        'by_order': {str(N): byN[N] for N in sorted(byN)},
        'tau_dist': {str(k): v for k, v in sorted(tau_dist.items())},
        'tau_by_order': {str(N): {str(k): v for k, v in sorted(tau_by_N[N].items())} for N in sorted(tau_by_N)},
        'boundary_failures': bfail,
        'boundary_failures_tau1': bfail_tau1,
        'tau1_nonboundary': tau1_nonbfail,
    }
    pickle.dump(rows, open('census.pkl', 'wb'))
    json.dump(summary, open('census_summary.json', 'w'), indent=2)
    print('SUMMARY', json.dumps(summary, indent=2))
    print('total time %.2fs' % (time.time()-t0))

if __name__ == '__main__':
    main()
