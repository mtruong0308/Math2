import sys,pickle,itertools
sys.path.insert(0,'../../../.ultramath/smxplacod/m4')
from collections import defaultdict
from metric import canonicalize, find_anti_isometry, MG
reps=pickle.load(open('classes2.pkl','rb'))
# build lookup and reality flags
lookup={}
info={}
for e,lst in reps.items():
    for idx,(m,g) in enumerate(lst):
        g=canonicalize(g)
        key=(g.mods, tuple(sorted(g.value_dist().items())))
        # reality from previous? recompute cached
        sig=find_anti_isometry(g)
        lookup[key]=(e,idx,m,g)
        info[(e,idx)]={'m':m,'g':g,'real':sig is not None,'c':g.gauss_c()[0]}
print("built lookup",len(lookup))
# find real/chiral counts
for e in sorted(reps): print("e",e,"real",sum(info[(e,i)]['real'] for i in range(len(reps[e]))))
def keyof(g):
    g=canonicalize(g)
    return (g.mods, tuple(sorted(g.value_dist().items())))
failures=[]
for b in range(0,8):
    for c in range(0,8-b):
        for i,(mb,B) in enumerate(reps[b]):
            if not info[(b,i)]['real']: continue
            for j,(mc,C) in enumerate(reps[c]):
                if info[(c,j)]['real']: continue
                A=canonicalize(B.orthogonal(C))
                key=keyof(A)
                if key not in lookup:
                    print("MISSING",b,c,mb,mc); continue
                e,idx,m,g=lookup[key]
                if info[(e,idx)]['real']:
                    failures.append((e+0,b,c,i,j,mb,mc,m,info[(e,idx)]['c'],info[(b,i)]['c'],info[(c,j)]['c']))
print("num failures (B real, C chiral, A real):",len(failures))
from collections import Counter
cnt=Counter((f[0],f[1],f[2]) for f in failures)
print("counts by (eA,eB,eC):",dict(sorted(cnt.items())))
# minimal eA
minA=min(f[0] for f in failures) if failures else None
print("min exp A:",minA, "order", 2**minA if minA is not None else None)
for f in failures:
    if f[0]==minA:
        print("MIN EXAMPLE: Aexp",f[0],"Bexp",f[1],"Cexp",f[2],"mB",f[5],"mC",f[6],"mA",f[7],"c's",f[8:])
# also count all failures at 128 maybe unique triples up to C vs -C
