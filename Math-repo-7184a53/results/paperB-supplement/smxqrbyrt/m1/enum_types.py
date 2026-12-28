from math import prod, factorial
from collections import Counter

# component: (name, rank, det, out_order)
comps=[]
for n in range(1,18):
    out = 1 if n==1 else 2
    comps.append((f'A{n}', n, n+1, out))
for n in range(4,18):
    out = 6 if n==4 else 2
    comps.append((f'D{n}', n, 4, out))
comps += [('E6',6,3,2),('E7',7,2,1),('E8',8,1,1)]

def out_order(multiset):
    # multiset list of names
    cnt=Counter(multiset)
    o=1
    for name,m in cnt.items():
        info=next(c for c in comps if c[0]==name)
        o *= (info[3]**m)*factorial(m)
    return o

results=[]
def rec(start, rem, cur, det):
    if rem==0:
        if det%8==0:
            q=det//8
            m=int(round(q**0.5))
            if m*m==q and 1<=m<=4:
                results.append((tuple(cur),det,m,out_order(cur)))
        return
    for i in range(start,len(comps)):
        name,rk,d,o=comps[i]
        if rk<=rem and det*d<=128:
            rec(i, rem-rk, cur+[name], det*d)
rec(0,17,[],1)
return_results=results
print("num types",len(results))
by_m=Counter(r[2] for r in results)
print("by m",by_m)
print("max |Out|",max(r[3] for r in results))
for r in sorted(results,key=lambda x:(x[2],-x[3],x[0])):
    print(r)
