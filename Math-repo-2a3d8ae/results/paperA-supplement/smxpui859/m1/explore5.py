from fqm import *
from fractions import Fraction
from functools import lru_cache
blocks = {
 'A1': (1, bil_cyclic(1,1)),
 'A2a': (2, bil_cyclic(2,1)), 'A2b': (2, bil_cyclic(2,3)),
}
for u in [1,3,5,7]:
    blocks['A3_%d'%u]=(3, bil_cyclic(3,u))
    blocks['A4_%d'%u]=(4, bil_cyclic(4,u))
blocks['F1']=(2,bil_F(1)); blocks['F2']=(4,bil_F(2)); blocks['F3']=(6,bil_F(3))
names=list(blocks)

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
    return direct_sum_list(Fs) if Fs else Form([], [], 'bil')

@lru_cache(maxsize=None)
def auts_of(mods):
    return aut_group(mods)

def iso(F1,F2):
    if F1.mods!=F2.mods: return False
    return is_isometric_quad(F1,F2,auts=auts_of(F1.mods))

for e in [4,5]:
    mslist=multiset_forms(e)
    bymod={}
    for ms in mslist:
        F=mk(ms)
        if len(F.mods)>3: continue  # skip high rank
        bymod.setdefault(F.mods,[]).append((ms,F))
    print('=== exp',e)
    for mods,items in sorted(bymod.items()):
        classes=[]
        for ms,F in items:
            placed=False
            for cl in classes:
                if iso(F, cl[0][1]):
                    cl.append((ms,F)); placed=True; break
            if not placed: classes.append([(ms,F)])
        rel=[ ['+'.join(ms) for ms,_ in cl] for cl in classes if len(cl)>1]
        print(' mods',mods,'#ms',len(items),'#classes',len(classes))
        for cl in classes:
            print('   ', ['+'.join(ms) for ms,_ in cl])
