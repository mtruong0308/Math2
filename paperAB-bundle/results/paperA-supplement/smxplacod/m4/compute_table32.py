import sys
sys.path.insert(0,'.')
from collections import Counter, defaultdict
from enum_small import all_classes
from cyc import gauss_sum_c

def is_twist_real(g):
    vd=g.value_dist()
    return all(vd.get(v,0)==vd.get((-v)%1,0) for v in vd)

rows=[]
agg=Counter()
total_c=Counter()
material=[]
for N in range(1,33):
    cls=all_classes(N)
    ccount=Counter()
    nreal=0; ngauss=0
    for g in cls:
        qv=g.qvals()
        c,_,_=gauss_sum_c(g.mods,qv)
        ccount[c]+=1
        total_c[c]+=1
        r=is_twist_real(g)
        gr=(c in (0,4))
        nreal+=r; ngauss+=gr
        agg['classes']+=1; agg['real']+=r; agg['gauss']+=gr
        material.append((N,g, c, r, gr))
    rows.append((N,len(cls),nreal,ngauss,ccount))
    print("N=%2d cls=%2d real=%2d gauss=%2d c-dist=%s"%(N,len(cls),nreal,ngauss,dict(sorted(ccount.items()))))
print("TOTALS", agg, "c-dist", dict(sorted(total_c.items())))
# save material for later (pickle)
import pickle
with open('table32.pkl','wb') as f:
    pickle.dump([(N,g,c,r,gr) for (N,g,c,r,gr) in material], f)
