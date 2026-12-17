from fractions import Fraction
from itertools import product, combinations_with_replacement
from collections import defaultdict
exec(open('scripts/examples.py').read().split('# Q0')[0])

# blocks represented as (name, mods, q, order, s)
def C(r,t):
    m=2**r
    t=t%(2**(r+1))
    q=lambda v, m=m, t=t, r=r: Fraction(t*(v[0]%m)**2, 2**(r+1)) % 1
    # c formula and s
    eps = 0 if t%8 in (1,7) else 1
    c=(t+4*r*eps)%8
    if r%2==1:
        s = 1 if t%4==1 else -1
    else:
        # representative of t mod8 in {-3,-1,1,3}
        rep = t%8
        s = {1:1,3:3,5:-3,7:-1}[rep]
    assert s%8==c, (r,t,s,c)
    return (f"C_{r}({t})", [m], q, 2**r, s, c)

def E(r):
    m=2**r
    q=lambda v, m=m: Fraction(v[0]*v[1], m) % 1
    return (f"E_{r}", [m,m], q, m*m, 0, 0)

def F(r):
    m=2**r
    q=lambda v, m=m: Fraction(v[0]**2+v[0]*v[1]+v[1]**2, m) % 1
    c=(4*r)%8
    s=4 if r%2==1 else 0
    return (f"F_{r}", [m,m], q, m*m, s, c)

# generate all block multisets of total order <=16
blocks=[C(1,1),C(1,3),E(1),F(1), C(2,1),C(2,3),C(2,5),C(2,7),E(2),F(2), C(3,1),C(3,3),C(3,5),C(3,7), C(4,1),C(4,3),C(4,5),C(4,7)]
# Note C(1,1)=C_1(1), C(1,3)=C_1(3); E(1),F(1) rank2 order4; C(2,*) order4; E(2),F(2) order16; C(3,*) order8; C(4,*) order16
# group by group type and order <=16
def mul_mods(mods1, mods2):
    return tuple(sorted(mods1+mods2))

# enumerate multisets via recursion with order <=16
from functools import lru_cache
multisets=[]
def rec(idx, current, order):
    if order<=16:
        multisets.append(tuple(current))
    if idx>=len(blocks): return
    # choose k copies of blocks[idx]
    b=blocks[idx]
    k=0
    while order*(b[3]**k) <= 16:
        rec(idx+1, current+[b]*k, order*(b[3]**k))
        k+=1
        if k>0 and order*(b[3]**k)>16: break
# simpler: recursive over blocks with skip/take
res=[]
def gen(i, cur, order):
    if i==len(blocks):
        res.append(tuple(cur)); return
    gen(i+1,cur,order)
    b=blocks[i]
    k=1
    while order*(b[3]**k)<=16:
        gen(i+1,cur+[b]*k, order*(b[3]**k))
        k+=1
gen(0,[],1)
# dedupe by tuple names
uniq={}
for ms in res:
    key=tuple(sorted(b[0] for b in ms))
    uniq[key]=ms
res=list(uniq.values())
print("multisets order<=16:",len(res))

# combine q for a multiset
def combine_q(ms):
    mods=[]
    offsets=[]
    for b in ms:
        offsets.append(len(mods))
        mods+=b[1]
    def q(v):
        total=Fraction(0)
        for b,off in zip(ms,offsets):
            total += b[2](tuple(v[off+i] for i in range(len(b[1]))))
        return total % 1
    return tuple(mods), q

# group by (mods, c)
groups=defaultdict(list)
for ms in res:
    mods,q=combine_q(ms)
    c=sum(b[5] for b in ms)%8
    s=sum(b[4] for b in ms)
    groups[(mods,c)].append((s,tuple(sorted(b[0] for b in ms)),q))

# check isometry classes within groups: compare s for isometric forms
for (mods,c), items in sorted(groups.items(), key=lambda kv:(sum(kv[0][0]),kv[0])):
    if len(items)<=1: continue
    # canonicalize orbits; brute-force auts
    autlist=auts(list(mods))
    els=elements(list(mods))
    # map q -> orbit signature
    def canon(q):
        sigs=[]
        for f in autlist:
            sigs.append(tuple(q(f[v]) for v in els))
        return min(sigs)
    bycanon=defaultdict(list)
    for s,name,q in items:
        bycanon[canon(q)].append((s,name))
    print("GROUP",mods,"c=",c,"#multisets",len(items),"#isoclasses",len(bycanon))
    for can, lst in bycanon.items():
        ss=set(s for s,n in lst)
        if len(ss)>1 or len(lst)>1:
            print("   class s values",ss,"names",[n for s,n in lst])
