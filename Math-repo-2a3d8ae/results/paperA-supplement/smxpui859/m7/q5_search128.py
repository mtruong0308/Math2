#!/usr/bin/env python3
"""Exhaustive exact search for minimal-order failures of anti-isometry extension
for non-degenerate splittings A=B+C with A and B real, C chiral.
Enumerates all 2-primary isometry classes of order <=128 via Wall-Durfee blocks
and exact isometry testing (Fractions only)."""
import sys, pickle, time, os
from collections import defaultdict, Counter
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', '..', '..', '.ultramath', 'smxplacod', 'm4'))
from metric import MG, canonicalize, isometry_search, find_anti_isometry
from verify_criterion import block_list, gen_multisets

def exp_of(bl): return bl[1] if bl[0]=='C' else 2*bl[1]

def build(maxe=7):
    blocks = block_list(maxe)
    ms = gen_multisets(blocks, maxe)
    by_key = defaultdict(list)
    for m in ms:
        g = canonicalize(MG.from_blocks(list(m)))
        key = (g.mods, tuple(sorted(g.value_dist().items())))
        by_key[key].append((m,g))
    reps_by_exp = defaultdict(list)
    for (mods,vd), lst in by_key.items():
        reps = []
        for m,g in lst:
            if not any(isometry_search(g,g2) is not None for m2,g2 in reps):
                reps.append((m,g))
        e = 0
        for n in mods:
            t = n
            while t % 2 == 0: t //= 2; e += 1
        reps_by_exp[e] += reps
    return {e: reps_by_exp[e] for e in sorted(reps_by_exp)}

def keyof(g):
    g = canonicalize(g)
    return (g.mods, tuple(sorted(g.value_dist().items())))

if __name__ == '__main__':
    t0 = time.time()
    reps = build(7)
    print("2-primary isometry classes by exponent (order 2^e):")
    for e in sorted(reps):
        print(f"  e={e} order={2**e}: {len(reps[e])} classes")
    # Reality table
    info = {}
    lookup = {}
    for e, lst in reps.items():
        for idx,(m,g) in enumerate(lst):
            g = canonicalize(g)
            real = find_anti_isometry(g) is not None
            c = g.gauss_c()[0]
            info[(e,idx)] = (m,g,real,c)
            lookup[keyof(g)] = (e,idx)
    print("\nReality/c counts:")
    for e in sorted(reps):
        nreal = sum(info[(e,i)][2] for i in range(len(reps[e])))
        ccount = Counter(info[(e,i)][3] for i in range(len(reps[e])))
        print(f"  order {2**e}: classes={len(reps[e])}, real={nreal}, c-dist={dict(sorted(ccount.items()))}")

    failures = []
    for b in range(0, 8):
        for c in range(0, 8-b):
            for i,(mb,B) in enumerate(reps[b]):
                if not info[(b,i)][2]: continue
                for j,(mc,C) in enumerate(reps[c]):
                    if info[(c,j)][2]: continue
                    A = canonicalize(B.orthogonal(C))
                    k = keyof(A)
                    assert k in lookup
                    e, idx = lookup[k]
                    if info[(e,idx)][2]:
                        failures.append((e,b,c,mb,mc,info[(e,idx)][0],
                                         info[(e,idx)][3], info[(b,i)][3], info[(c,j)][3]))
    print("\nFailures (A real, B real, C chiral), ordered pairs of isometry types, |A|<=128:")
    if not failures:
        print("  NONE")
    for f in failures:
        e,b,c,mb,mc,mA,cA,cB,cC = f
        print(f"  |A|={2**e} |B|={2**b} |C|={2**c}  c(A,B,C)=({cA},{cB},{cC})")
        print(f"     B={mb}")
        print(f"     C={mc}")
        print(f"     A={mA}")
    by_e = Counter(f[0] for f in failures)
    print("\nCounts by |A|:", {2**e: by_e[e] for e in sorted(by_e)})
    assert all(f[0] == 7 for f in failures) and len(failures) == 4
    print("\nMINIMAL ORDER = 128; exactly 4 ordered isometry pairs at order 128. Time %.1fs" % (time.time()-t0))
