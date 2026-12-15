"""Exhaustive search for an 'unlockable' diagonal Krein state on (1,1)^{x3}.

A Krein state on (1,1)^{x3} with a diagonal D-picture is a tuple d in Z_{>=0}^8,
indexed by eps in {0,1}^3, with  sum_eps (-1)^|eps| d_eps = 1.

Two properties are tested, both exactly (integer arithmetic, no floating point):

(a) CUT SEPARABILITY.  Theorem 4.3 of the entanglement paper, applied to each cut
    criterion for eta-separability across a cut with a single (1,1) factor on
    one side: with r_w = d_{0w} - d_{1w} and s_w = d_{1w},
        r_w >= 0 for all w,   (s_w > 0 => r_w > 0),   and (s = 0 or sum_w (-1)^|w| s_w > 0).

(b) FACE-DIFFERENCE SEPARABILITY.  A necessary condition for FULL eta-separability:
    the three face differences e_ab = d_ab0 - d_ab1, f_bc = d_0bc - d_1bc,
    g_ac = d_a0c - d_a1c are each eta-normalised two-party diagonal states, hence
    must satisfy the exact classical criterion E4:
        d_{01} >= d_{11},  d_{10} >= d_{11},  and (d_{11} > 0 => both strict).

A state that satisfies (a) for all three cuts but fails (b) is not a candidate for
unlockability: full separability would force (b).  A state satisfying (a) for all
three cuts and (b) is a survivor of both tests; whether it is fully separable is
the open question the paper records.

Usage:  python3 unlockable_search.py [MAXTRACE]
        MAXTRACE defaults to 21, i.e. every diagonal state with Tr D <= 21.
"""
import sys
from itertools import product

def E(n):        return list(product((0, 1), repeat=n))
def sgn(e):      return (-1) ** sum(e)
def etrace(d):   return sum(sgn(e) * d[e] for e in d)

def e4(d4):
    """Exact classical criterion E4 on a diagonal 4-vector indexed by (a,b) in {0,1}^2."""
    return (d4[(0, 1)] >= d4[(1, 1)] and d4[(1, 0)] >= d4[(1, 1)]
            and (d4[(1, 1)] <= 0 or (d4[(0, 1)] > d4[(1, 1)] and d4[(1, 0)] > d4[(1, 1)])))

def cut_ok(d, axis):
    """Theorem 4.3 applied to the cut {axis} | rest: exact eta-separability."""
    others = [j for j in range(3) if j != axis]
    s = {}
    for w in product((0, 1), repeat=2):
        e0 = [0, 0, 0]; e1 = [0, 0, 0]
        for k, j in enumerate(others):
            e0[j] = w[k]; e1[j] = w[k]
        e0[axis] = 0; e1[axis] = 1
        e0, e1 = tuple(e0), tuple(e1)
        if d[e0] < d[e1]:                      return False
        if d[e1] > 0 and not (d[e0] > d[e1]):  return False
        s[w] = d[e1]
    if all(v == 0 for v in s.values()):        return True
    return sum(sgn(w) * s[w] for w in s) > 0

def faces(d):
    """The three face differences, as diagonal 4-vectors."""
    fA = {(b, c): d[(0, b, c)] - d[(1, b, c)] for b in (0, 1) for c in (0, 1)}
    fB = {(a, c): d[(a, 0, c)] - d[(a, 1, c)] for a in (0, 1) for c in (0, 1)}
    fC = {(a, b): d[(a, b, 0)] - d[(a, b, 1)] for a in (0, 1) for b in (0, 1)}
    return fA, fB, fC

def main():
    maxT = int(sys.argv[1]) if len(sys.argv) > 1 else 21
    assert maxT % 2 == 1, "Tr D = 2*sum(odd entries)+1 is always odd"
    total = states_allcuts = survivors = nocand = 0
    witness = None
    # Tr D = sum_eps d_eps = 2*sum_{odd eps} d_eps + 1, so bound the odd sum.
    maxodd = (maxT - 1) // 2
    odd  = [e for e in E(3) if sum(e) % 2 == 1]
    even = [e for e in E(3) if sum(e) % 2 == 0]
    for vals in product(range(maxodd + 1), repeat=4):
        o = sum(vals)
        if o > maxodd: continue
        e = o + 1                                   # sum_even - sum_odd = 1
        for ev in product(range(e + 1), repeat=4):
            if sum(ev) != e: continue
            d = {}
            for k, idx in enumerate(even): d[idx] = ev[k]
            for k, idx in enumerate(odd):  d[idx] = vals[k]
            if etrace(d) != 1: continue
            total += 1
            if not all(cut_ok(d, ax) for ax in range(3)): continue
            states_allcuts += 1
            fA, fB, fC = faces(d)
            if e4(fA) and e4(fB) and e4(fC):
                survivors += 1
            else:
                nocand += 1
                if witness is None:
                    witness = (d, [e4(fA), e4(fB), e4(fC)])
    print(f"diagonal states with Tr D <= {maxT}:            {total}")
    print(f"  eta-separable across all three cuts:         {states_allcuts}")
    print(f"  of those, all three faces E4-separable:      {survivors}")
    print(f"  of those, some face NOT E4-separable:        {nocand}"
          f"{'   <-- candidate for unlockability' if nocand else '   -> no candidate'}")
    if witness:
        d, ok = witness
        print("  first witness:", sorted(d.items()), "faces separable:", ok)
    # sanity check: the counterexample of the notes has separable faces but is not cut-separable
    dstar = {(0,0,0):3,(0,0,1):2,(0,1,0):1,(0,1,1):1,(1,0,0):1,(1,0,1):1,(1,1,0):1,(1,1,1):1}
    fA, fB, fC = faces(dstar)
    print()
    print("sanity: d* = (3,2,1,1,1,1,1,1) has eta-trace", etrace(dstar),
          "and faces E4-separable:", e4(fA) and e4(fB) and e4(fC),
          "; cut-separable:", all(cut_ok(dstar, ax) for ax in range(3)))

if __name__ == "__main__":
    main()
