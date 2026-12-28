import sys,time,pickle
sys.path.insert(0,'../../../.ultramath/smxplacod/m4')
from metric import find_anti_isometry, isometry_search, canonicalize
reps=pickle.load(open('classes2.pkl','rb'))
for e in sorted(reps):
    t0=time.time(); nreal=0; fails=[]
    for m,g in reps[e]:
        sig=find_anti_isometry(g)
        if sig is not None: nreal+=1
        else: fails.append(m)
    print("order",2**e,"classes",len(reps[e]),"real",nreal,"time",round(time.time()-t0,2))
    if e<=5 and fails: print("  fails:",fails)
