from fractions import Fraction
from itertools import product
from collections import defaultdict
exec(open('scripts/examples.py').read().split('# Q0')[0])

L=32  # common denominator
def qint_mod(qfun, mods):
    els=elements(list(mods))
    return tuple((qfun(v)*L).numerator//(qfun(v)*L).denominator % L for v in els)

def C(r,t):
    m=2**r; t=t%(2**(r+1))
    def q(v): return Fraction(t*(v[0]%m)**2, 2**(r+1))
    eps = 0 if t%8 in (1,7) else 1
    c=(t+4*r*eps)%8
    if r%2==1: s = 1 if t%4==1 else -1
    else: s = {1:1,3:3,5:-3,7:-1}[t%8]
    return (f"C_{r}({t})",[m],q,2**r,s,c)
def E(r):
    m=2**r
    return (f"E_{r}",[m,m],lambda v: Fraction(v[0]*v[1],m),m*m,0,0)
def F(r):
    m=2**r
    return (f"F_{r}",[m,m],lambda v: Fraction(v[0]**2+v[0]*v[1]+v[1]**2,m),m*m,4 if r%2 else 0,(4*r)%8)

blocks=[C(1,1),C(1,3),E(1),F(1), C(2,1),C(2,3),C(2,5),C(2,7),E(2),F(2), C(3,1),C(3,3),C(3,5),C(3,7), C(4,1),C(4,3),C(4,5),C(4,7)]
gen_res=[]
def gen(i,cur,order):
    if i==len(blocks):
        gen_res.append(tuple(cur)); return
    gen(i+1,cur,order)
    b=blocks[i]; k=1
    while order*(b[3]**k)<=16:
        gen(i+1,cur+[b]*k,order*(b[3]**k)); k+=1
gen(0,[],1)
uniq={}
for ms in gen_res:
    uniq[tuple(sorted(b[0] for b in ms))]=ms
gen_res=list(uniq.values())

def combine(ms):
    mods=[]; offs=[]
    for b in ms:
        offs.append(len(mods)); mods+=b[1]
    def q(v):
        tot=Fraction(0)
        for b,off in zip(ms,offs):
            tot += b[2](tuple(v[off+i] for i in range(len(b[1]))))
        return tot % 1
    return tuple(mods),q

groups=defaultdict(list)
for ms in gen_res:
    mods,q=combine(ms)
    c=sum(b[5] for b in ms)%8; s=sum(b[4] for b in ms)
    qints=qint_mod(q,mods)
    groups[(mods,c)].append((s,tuple(sorted(b[0] for b in ms)),qints))

# cache automorphisms
aut_cache={}
def get_auts(mods):
    mods=tuple(mods)
    if mods not in aut_cache:
        # represent map as tuple of indices into els
        els=elements(list(mods)); idx={v:i for i,v in enumerate(els)}
        aut_cache[mods]=[tuple(idx[f[v]] for v in els) for f in auts(list(mods))]
    return aut_cache[mods]

for (mods,c),items in sorted(groups.items(), key=lambda kv: sum(kv[0][0])):
    if len(items)<=1: continue
    els=elements(list(mods))
    A=get_auts(mods)
    # canonical forms
    bycanon=defaultdict(list)
    for s,name,q in items:
        best=None
        for f in A:
            # f tuple maps index -> index
            sig=tuple(q[f[i]] for i in range(len(els)))
            if best is None or sig<best: best=sig
        bycanon[best].append((s,name))
    print("GROUP",mods,"c=",c,"#ms",len(items),"#classes",len(bycanon))
    for can,lst in bycanon.items():
        ss=set(s for s,n in lst)
        if len(lst)>1 or len(ss)>1:
            print("   s=",ss," names=",[n for s,n in lst])
