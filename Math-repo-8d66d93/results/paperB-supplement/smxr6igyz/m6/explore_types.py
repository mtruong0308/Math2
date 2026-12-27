import sys, time
from math import isqrt
from collections import Counter
from lib_rank17 import *

def enumerate_ADE_types_target(rank_target, maxdet, det_unit=4):
    comps = []
    for n in range(1, rank_target + 1):
        d = n + 1
        if d <= maxdet:
            comps.append((f'A{n}', n, d))
    for n in range(4, rank_target + 1):
        if 4 <= maxdet:
            comps.append((f'D{n}', n, 4))
    for name, rk, d in [('E6', 6, 3), ('E7', 7, 2), ('E8', 8, 1)]:
        if rk <= rank_target and d <= maxdet:
            comps.append((name, rk, d))
    results = []
    def rec(start, rem, cur, det):
        if rem == 0:
            if det % det_unit == 0:
                q = det // det_unit
                m = isqrt(q)
                if m*m == q and det <= maxdet:
                    results.append((tuple(cur), det, m))
            return
        for i in range(start, len(comps)):
            name, rk, d = comps[i]
            if rk <= rem and det * d <= maxdet:
                rec(i, rem - rk, cur + [name], det * d)
    rec(0, rank_target, [], 1)
    results.sort(key=lambda x: (x[2], x[1], x[0]))
    return results

rank = int(sys.argv[1]) if len(sys.argv)>1 else 18
maxdet = int(sys.argv[2]) if len(sys.argv)>2 else 256
types = enumerate_ADE_types_target(rank, maxdet, 4)
print("rank", rank, "maxdet", maxdet, "num types", len(types))
by_m = Counter(m for _,_,m in types)
print("by m", dict(sorted(by_m.items())))
# Out order and presence of order-4 elements
def has_order4(comps):
    # Out(R) = prod_F (Out(F) wr S_{c_F}); check any element of order 4 exists
    cnt = Counter(comps)
    for name, mult in cnt.items():
        _, _, oi = component_info(name)
        if oi == 1:
            if mult >= 4: return True
        else:
            if mult >= 2: return True  # Out(F) wr S_2 contains order 4 when oi>=2
            # irreducible Out(F) itself has order 4? A_n C2, D4 S3, D_n C2, E6 C2 -> no
    return False
cands = [t for t in types if has_order4(t[0])]
print("num types with order-4 element in Out:", len(cands))
print("by m:", dict(sorted(Counter(m for _,_,m in cands).items())))
for comps, det, m in cands[:80]:
    print(comps, "det", det, "m", m, "|Out|", out_order_formula(comps))
