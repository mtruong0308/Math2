import sympy as sp
from functools import lru_cache

# generate ADE component types with rank<=23 and determinant
comps=[]
for n in range(1,24):
    comps.append(('A%d'%n, n, n+1))
for n in range(4,24):
    comps.append(('D%d'%n, n, 4))
comps.append(('E6',6,3))
comps.append(('E7',7,2))
comps.append(('E8',8,1))
# sort by rank for recursion
N=23
results=[]
def rec(start, rem_rank, names, det):
    if rem_rank==0:
        # check det=8*square
        d=det
        # det = 8*m^2?
        if d%8==0:
            t=d//8
            # check square
            r=sp.integer_nthroot(t,2)
            if r[1]:
                results.append((tuple(names), d, r[0]))
        return
    for i in range(start,len(comps)):
        name,r,dd=comps[i]
        if r>rem_rank: continue
        # deterministic ordering by index
        rec(i, rem_rank-r, names+[name], det*dd)

# Components list sorted by rank then name; recursion allows repetitions
comps.sort(key=lambda x:(x[1],x[0]))
# need avoid duplicates due to sort order? rec(i) with i nondecreasing indexes gives unique multisets
import sys
sys.setrecursionlimit(10000)
rec(0,N,[],1)
print("number of ADE root systems rank 23 with det=8m^2:", len(results))
from collections import Counter
mc=Counter(m for _,_,m in results)
print("distribution by m:", sorted(mc.items())[:60])
print("max m:", max(mc))
# distribution by determinant
dc=Counter(d for _,d,_ in results)
print("num distinct det:", len(dc))
# show largest determinants/some
for t in sorted(results, key=lambda x:-x[2])[:20]:
    print(t)
