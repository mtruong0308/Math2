import sys
sys.path.insert(0,'scripts')
from collections import defaultdict, Counter
from fractions import Fraction
from metric import MG, canonicalize, primary_part, isometry_search
from blocks2 import reps_2power, key_of
from smin_nikulin import U2_from_multiset, has_C1

def intrinsic_split_C1(g2):
    if g2.r==0: return False
    # elements x with 2x=0
    from itertools import product
    for x in product(*[range(m) for m in g2.mods]):
        if all((2*xi)%m==0 for xi,m in zip(x,g2.mods)):
            q=g2.q(x)
            # q in {1/4,3/4} mod1
            if q.denominator==4 and q.numerator%2==1:
                return True
    return False

for e in range(1,7):
    reps, mlist, nms = reps_2power(e)
    bad_split=0; bad_u=0; multi_c1=0
    for g,ms in zip(reps,mlist):
        g=canonicalize(g)
        hasc=any(has_C1(m) for m in ms)
        no_c1=[m for m in ms if not has_C1(m)]
        intr=intrinsic_split_C1(g)
        if hasc!=intr:
            # Could be decomposition with C1 but intrinsic criterion says no? Check
            bad_split+=1
            if bad_split<5: print("SPLIT MISMATCH e",e,g.mods,g.a, "hasc",hasc,"intr",intr,"blocks",ms[:3])
        # U2 values over no-C1 decompositions
        Us=set(U2_from_multiset(m) for m in no_c1)
        if len(Us)>1:
            bad_u+=1
            if bad_u<5: print("U2 VARIES",e,g.mods,g.a,Us,[m for m in ms if not has_C1(m)][:5])
        # check if hasc true but there is no_c1 decomposition (mixed)
        if hasc and no_c1: multi_c1+=1
    print("e",e,"classes",len(reps),"split mismatches",bad_split,"U2 varies",bad_u,"mixed C1/noC1",multi_c1)
