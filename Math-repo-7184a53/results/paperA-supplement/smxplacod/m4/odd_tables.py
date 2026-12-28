import sys
sys.path.insert(0,'.')
from collections import Counter
from enum_small import all_classes, odd_reps, abelian_types
from cyc import gauss_sum_c
from metric import find_anti_isometry

def is_twist_real(g):
    vd=g.value_dist()
    return all(vd.get(v,0)==vd.get((-v)%1,0) for v in vd)

def analyze_odd(N, want_inv=False):
    cls=all_classes(N)
    cdist=Counter(); nreal=0; ngauss=0; ninv=0; nfail=0
    for g in cls:
        c=g.gauss_c()[0]; cdist[c]+=1
        r=is_twist_real(g); gr=(c in (0,4))
        nreal+=r; ngauss+=gr
        if want_inv and r:
            sig=find_anti_isometry(g, want_involution=True)
            if sig is not None: ninv+=1
    print("N=%d: classes=%d real=%d gauss=%d inv=%d c-dist=%s"%(N,len(cls),nreal,ngauss,ninv,dict(sorted(cdist.items()))))
    return cls

if __name__=="__main__":
    for N,wi in [(9,True),(25,True),(27,False),(49,False),(81,True),(121,False),(125,True)]:
        analyze_odd(N, want_inv=wi)
