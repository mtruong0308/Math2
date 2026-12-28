import sympy as sp
from collections import Counter
comps=[]
for n in range(1,23): comps.append(('A%d'%n,n,n+1))
for n in range(4,23): comps.append(('D%d'%n,n,4))
comps += [('E6',6,3),('E7',7,2),('E8',8,1)]
comps.sort(key=lambda x:(x[1],x[0]))
res=[]
def rec(start,rem,names,det):
    if rem==0:
        if det%4==0:
            t=det//4; r=sp.integer_nthroot(t,2)
            if r[1]: res.append((tuple(names),det,r[0]))
        return
    for i in range(start,len(comps)):
        name,rk,d=comps[i]
        if rk<=rem: rec(i,rem-rk,names+[name],det*d)
rec(0,22,[],1)
print("rank22 types det=4k^2:",len(res))
print(Counter(k for _,_,k in res).most_common(20))
print("distinct dets",len(set(d for _,d,_ in res)))
