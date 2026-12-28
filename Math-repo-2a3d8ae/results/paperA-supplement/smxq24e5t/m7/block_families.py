"""Closed-form tau on the block families (exact block arithmetic).

C_r(t): r=1..12, t odd mod 8 (t=1,3,5,7; C_1(t) depends on t mod 4);
E_r,F_r: r=1..6; O(p,k,u): odd p, p^k <= 125, u=1 and one nonresidue mod p.
"""
import json
from collections import Counter
import qflib
from tau_lib import tau_qs_relation, boundary_bit

out = []


def add(bl):
    r = tau_qs_relation(bl)
    eps, _ = boundary_bit(bl)
    out.append(dict(block=str(bl), N=r['N'], c=r['c'], ell=r['ell'],
                    eps=eps, s_min=r['s_min'], tau=r['tau'],
                    q_s=r['q_s'], delta_m6=r['delta_m6']))


for r in range(1, 13):
    ts = (1, 3) if r == 1 else (1, 3, 5, 7)
    for t in ts:
        add((('C', r, t),))
for r in range(1, 7):
    add((('E', r),))
    add((('F', r),))


def nonresidue(p):
    for a in range(2, p):
        if pow(a, (p - 1) // 2, p) == p - 1:
            return a

for p in [3, 5, 7, 11, 13]:
    k = 1
    while p ** k <= 125:
        nr = nonresidue(p)
        for u in (1, nr):
            add((('U', p, k, u),))
        k += 1

json.dump(out, open('cert_block_families.json', 'w'), indent=1, sort_keys=True)
print('block entries:', len(out))
# concise summary for C_r(t), E_r, F_r
for bl in ['C', 'E', 'F']:
    print('---', bl)
    for x in out:
        if x['block'].startswith("(('%s'" % bl):
            print(x['block'], 'c=%d ell=%d eps=%d s_min=%d tau=%d' %
                  (x['c'], x['ell'], x['eps'], x['s_min'], x['tau']))
print('O-block tau distribution:', Counter(x['tau'] for x in out
                                           if x['block'].startswith("(('U'")))
print('wrote cert_block_families.json')
