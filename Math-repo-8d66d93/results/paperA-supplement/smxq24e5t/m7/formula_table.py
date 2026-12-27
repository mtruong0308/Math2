"""Exhaustive algebraic check of the closed formula on all (b,c,eps) triples.

For ell=8a+b (a in {0,1,2}, b in 0..7), c in Z/8, eps in {0,1}, computes
s_min from the accepted formula (1.1) and compares tau=(s_min-chat(c))/8 with
the closed formula (2.1) and the equivalent ceiling formula (2.2).
"""
import json
bad = []
rows = 0
for a in (0, 1, 2):
    for b in range(8):
        ell = 8 * a + b
        if ell == 0:
            continue  # trivial group is separate
        for c in range(8):
            for eps in (0, 1):
                cb = c % 8
                delta = (cb - b) % 8
                r0 = ell + delta
                s_min = r0 if (delta != 0 or eps == 1) else r0 + 8
                chat = 8 if c == 0 else c
                tau_def = (s_min - chat) // 8
                tau_closed = (a + (1 if b > cb else 0) - (1 if c == 0 else 0)
                              + (1 if (b == cb and eps == 0) else 0))
                tau_ceil = ((ell - cb + 7) // 8 - (1 if c == 0 else 0)
                            + (1 if (ell % 8 == cb and eps == 0) else 0))
                rows += 1
                if not (tau_def == tau_closed == tau_ceil):
                    bad.append((a, b, c, eps, s_min, tau_def, tau_closed, tau_ceil))
                if tau_closed < 0:
                    bad.append(('negative', a, b, c, eps))
print('triples checked:', rows, 'mismatches:', len(bad))
assert not bad
json.dump(dict(triples=rows, mismatches=0, a_values=[0, 1, 2], b_values=list(range(8))),
          open('cert_formula_table.json', 'w'), indent=1, sort_keys=True)
print('wrote cert_formula_table.json')
