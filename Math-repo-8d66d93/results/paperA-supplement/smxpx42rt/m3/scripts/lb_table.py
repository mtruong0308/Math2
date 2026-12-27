import sys, itertools
sys.path.insert(0,'scripts')
from fractions import Fraction
from collections import Counter, defaultdict
from metric import MG, canonicalize, isometry_search, direct_sum
from cyc import gauss_sum_c
from enum_small import all_classes
from blocks2 import reps_2power, block_options, gen_multisets

def p_length(g, p):
    # number of cyclic summands of p-primary part = minimal generators
    return sum(1 for n in g.mods if n % p == 0)

def c_of(g):
    return g.gauss_c()[0]

def lb_for(g, r2):
    c = c_of(g)
    l = max([r2] + [p_length(g,p) for p in (3,5,7,11,13) if any(n%p==0 for n in g.mods)])
    # smallest r >= l with r ≡ c mod 8
    r = c
    while r < l: r += 8
    return r

# 2-power classes for e<=6 with r2
data2 = {}
for e in range(1,7):
    reps, ms, nms = reps_2power(e)
    for g, mlist in zip(reps, ms):
        r2 = min(sum(1 if b[0]=='C' else (2 if b[0]=='E' else 4) for b in m) for m in mlist)
        g = canonicalize(g)
        key = (g.mods, tuple(sorted(g.value_dist().items())))
        data2[key] = (g, r2, e)

# Also classes from all_classes for N<=32; match to 2-parts
for N in range(1,33):
    cls = all_classes(N)
    lbs = Counter()
    details = []
    for g in cls:
        # 2-primary part
        from metric import primary_part
        g2 = primary_part(g, 2) if any(n%2==0 for n in g.mods) else None
        if g2 is None or g2.size()==1:
            r2 = 0
        else:
            g2c = canonicalize(g2)
            key = (g2c.mods, tuple(sorted(g2c.value_dist().items())))
            if key not in data2:
                print("missing 2-part", N, g.mods, g2c.mods, key[0]); continue
            r2 = data2[key][1]
        lb = lb_for(g, r2)
        lbs[lb]+=1
        details.append((g, lb, r2, c_of(g)))
    print("N=%2d classes=%2d LBdist=%s" % (N, len(cls), dict(sorted(lbs.items()))))
