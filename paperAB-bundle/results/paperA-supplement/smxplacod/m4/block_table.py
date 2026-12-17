import sys, itertools
sys.path.insert(0,'.')
from lattice import lattice_mg, signature, det
from metric import MG, isometry_search
from construct_blocks import realize_C3
from construct_F import realize_F
from find_missing import find_rank2
import sympy as sp

def same(mg,T):
    return mg.mods==T.mods and mg.value_dist()==T.value_dist()

def check(G, block):
    T=MG.from_blocks([block])
    mg=lattice_mg(G)
    sig,(p,q)=signature(G)
    c=mg.gauss_c()[0]
    ok = same(mg,T) and (sig%8)==c==(T.gauss_c()[0])
    return ok, sig, c, det(G), len(G), mg.mods

def gram_str(G):
    return "["+", ".join("["+",".join(str(x) for x in row)+"]" for row in G)+"]"

rows=[]
# C_r(t), r<=8
for r in range(1,9):
    ts=[1,3] if r==1 else [1,3,5,7]
    for t in ts:
        block=('C',r,t)
        if t==1: G=[[2**r]]
        elif t==7: G=[[-2**r]]
        elif t==3: G=realize_C3(r)
        elif t==5:
            G3=realize_C3(r); G=[[-x for x in row] for row in G3]
        ok,sig,c,d,rnk,mods=check(G,block)
        assert ok, (block,G,sig,c,mods)
        rows.append(("C_%d(%d)"%(r,t), "Z/%d"%2**r, "t x^2/2^{r+1}", c, G, d, rnk, sig, "yes" if ok else "NO"))
# E_r, F_r r<=6
for r in range(1,7):
    block=('E',r); G=[[0,2**r],[2**r,0]]
    ok,sig,c,d,rnk,mods=check(G,block); assert ok
    rows.append(("E_%d"%r, "(Z/%d)^2"%2**r, "xy/2^r", c, G, d, rnk, sig, "yes"))
    block=('F',r)
    res=realize_F(r, sign=(1 if r%2==1 else -1))
    G=res[0]
    ok,sig,c,d,rnk,mods=check(G,block); assert ok, (block,G)
    rows.append(("F_%d"%r, "(Z/%d)^2"%2**r, "(x^2+xy+y^2)/2^r", c, G, d, rnk, sig, "yes"))

# odd blocks: ALL (p,k) with p odd prime, p^k <= 125
def nr_of(p):
    for a in range(2,p):
        if pow(a,(p-1)//2,p)==p-1: return a
def cvalue(p,k,u):
    if k%2==0: return 0
    if p%4==3: return 2 if pow(u,(p-1)//2,p)==1 else 6
    return 0 if pow(u,(p-1)//2,p)==1 else 4

def I_plus_mJ(m):
    return [[1+m if i==j else m for j in range(4)] for i in range(4)]

# c=4 cases: p==1 mod 4, k=1 (non-square class) and 5^3=125
# p=5 mod 8: clean I+mJ with m=(p-1)/4 or (125-1)/4=31
# p=1 mod 8: explicit positive definite rank-4 search matrices
rank4_pd={
 17: [[6,-3,-3,-2],[-3,2,3,0],[-3,3,8,-3],[-2,0,-3,6]],
 41: [[4,0,-2,3],[0,4,-3,0],[-2,-3,6,0],[3,0,0,4]],
 73: [[6,-1,-4,4],[-1,8,0,-1],[-4,0,4,-1],[4,-1,-1,6]],
 89: [[8,-3,5,4],[-3,8,-4,-2],[5,-4,6,1],[4,-2,1,4]],
 97: [[6,5,4,1],[5,8,3,-3],[4,3,6,-2],[1,-3,-2,8]],
 113: [[8,1,0,-4],[1,6,0,5],[0,0,4,1],[-4,5,1,8]],
}

primes=[int(p) for p in sp.primerange(3,126)]
pairs=[]
for p in primes:
    k=1
    while p**k<=125:
        pairs.append((p,k)); k+=1

for p,k in pairs:
    D=p**k; nr=nr_of(p)
    for u in [1,nr]:
        block=('U',p,k,u); T=MG.from_blocks([block]); cT=T.gauss_c()[0]
        G=None
        if cT==4:
            if (p,k)==(5,3):
                G=I_plus_mJ(31)
            elif p%8==5:
                G=I_plus_mJ((p-1)//4)
            else:
                G=rank4_pd[p]
        else:
            G=find_rank2(T,D,amax=80,bmax=120,cmax=80)
        assert G is not None, (p,k,u,cT)
        ok,sig,c,d,rnk,mods=check(G,block)
        assert ok, (block,G,sig,c,cT,mods)
        rows.append(("U(%d,%d,%d)"%(p,k,u), "Z/%d"%D, "%d x^2/%d"%(u,D), c, G, d, rnk, sig, "yes"))

with open('block_table.md','w') as f:
    f.write("| block | group | q | c | Gram matrix G | det | rank | signature | sig mod8 = c |\n")
    f.write("|---|---|---|---|---|---|---|---|---|\n")
    for r in rows:
        name,group,q,c,G,d,rnk,sig,ok=r
        f.write("| %s | %s | %s | %d | `%s` | %d | %d | %d | %s |\n"%(name,group,q,c,gram_str(G),d,rnk,sig,ok))
print("rows:",len(rows))
from collections import Counter
print("by family:", Counter(r[0][0] for r in rows))
print("U-blocks:", sum(1 for r in rows if r[0].startswith('U')))
print("C-blocks:", sum(1 for r in rows if r[0].startswith('C')))
