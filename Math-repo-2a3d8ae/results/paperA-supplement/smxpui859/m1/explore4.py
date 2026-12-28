from fqm import *
from fractions import Fraction

blocks = {
 'A1': (1, bil_cyclic(1,1)),
 'A2a': (2, bil_cyclic(2,1)), 'A2b': (2, bil_cyclic(2,3)),
 'A3a': (3, bil_cyclic(3,1)), 'A3b': (3, bil_cyclic(3,3)),
 'A3c': (3, bil_cyclic(3,5)), 'A3d': (3, bil_cyclic(3,7)),
 'F1': (2, bil_F(1)),
 'F2': (4, bil_F(2)),
}
names=list(blocks)
from itertools import combinations_with_replacement

def multiset_forms(total_exp):
    out=[]
    def rec(start, rem, acc):
        if rem==0:
            out.append(tuple(acc)); return
        for i in range(start,len(names)):
            nm=names[i]; ex=blocks[nm][0]
            if ex<=rem:
                rec(i, rem-ex, acc+[nm])
    rec(0,total_exp,[])
    return out

def mk(ms):
    Fs=[blocks[nm][1] for nm in ms]
    if not Fs:
        return Form([], [], 'bil')
    return direct_sum_list(Fs)

# trivial group Form([],[],'bil') may fail validation? test
try:
    T=Form([], [], 'bil'); print('trivial ok', T.size, T.is_nondegenerate())
except Exception as e:
    print('trivial err',e)

# test isometry among block multisets using automorphism groups (skip if aut huge)
from functools import lru_cache
@lru_cache(maxsize=None)
def auts_of(mods):
    return aut_group(mods)

def iso(F1,F2):
    if F1.mods!=F2.mods: return False
    if F1.mods in [(2,2,2,2)]: return None
    return is_isometric_quad(F1,F2,auts=auts_of(F1.mods))

for e in range(0,5):
    mslist=multiset_forms(e)
    # group by mods
    bymod={}
    for ms in mslist:
        F=mk(ms)
        bymod.setdefault(F.mods,[]).append((ms,F))
    print('=== total exponent',e,'multisets',len(mslist))
    for mods,items in sorted(bymod.items()):
        # union find isometry classes
        classes=[]
        for ms,F in items:
            placed=False
            for cl in classes:
                r=iso(F, cl[0][1])
                if r is None:
                    # cannot decide brute; use invariants
                    continue
                if r:
                    cl.append((ms,F)); placed=True; break
            if not placed:
                classes.append([(ms,F)])
        print(' mods',mods,'#ms',len(items),'#classes',len(classes))
        for cl in classes:
            print('   ', [ ''.join(ms) for ms,_ in cl][:12], '...' if len(cl)>12 else '')
