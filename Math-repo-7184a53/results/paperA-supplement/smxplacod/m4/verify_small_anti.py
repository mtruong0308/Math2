import sys, pickle
sys.path.insert(0,'.')
from collections import Counter
from enum_small import all_classes
from cyc import gauss_sum_c
from metric import find_anti_isometry
from enum_small import odd_reps, abelian_types

def is_twist_real(g):
    vd=g.value_dist()
    return all(vd.get(v,0)==vd.get((-v)%1,0) for v in vd)

if __name__=="__main__":
    mat=pickle.load(open('table32.pkl','rb'))
    print("=== anti-isometry and involution counts for |A|<=32 ===")
    inv_by_N=Counter(); real_by_N=Counter()
    for N in range(1,33):
        cls=all_classes(N)
        nreal=0; ninv=0; fail=0
        for g in cls:
            r=is_twist_real(g)
            if not r: continue
            nreal+=1
            sig=find_anti_isometry(g, want_involution=False)
            if sig is None: fail+=1
            sigi=find_anti_isometry(g, want_involution=True)
            if sigi is not None: ninv+=1
        real_by_N[N]=nreal; inv_by_N[N]=ninv
        if nreal or ninv:
            print("N=%2d real=%2d inv=%2d failures=%d"%(N,nreal,ninv,fail))
    print("total real", sum(real_by_N.values()), "total inv", sum(inv_by_N.values()), "failures", sum(1 for _ in []))
