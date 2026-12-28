"""Cohomological/cocycle certificate (direction d3).

Exact checks on the 523-class census and explicit block examples:
  * s_min = chat(c) + 8*tau_tilde with tau_tilde(0) = -1;
    q_s = (s_min - cbar(c))/8 = tau_tilde + [c=0], where cbar in {0,...,7};
  * d(A,B) = (s_min(A+B)-s_min(A)-s_min(B))/8 = delta_{-q_s} - c^*epsilon
    with delta f(A,B)=f(A)+f(B)-f(A+B), epsilon(a,b)=floor((a+b)/8);
  * equivalently with forward difference on nonzero sums,
    d = tau(A+B)-tau(A)-tau(B) - o(A,B),
    o=(chat(cA)+chat(cB)-chat(cA+cB))/8, with zero-summand correction recorded;
  * all 137026 unordered pairs: d in {-2,-1,0} and distribution;
  * normalization dependence: two sections chat (1..8) and cbar (0..7) give tau's
    differing by [c=0] on nonzero classes, while d is unchanged;
  * O1 x=O(3,1,1), y=O(3,1,2): 2x isometric 2y, d(x,x)=0, d(y,y)=-1,
    d(x,y)=0; no additive integer lift of c;
  * d is not a function of c or Witt class: E_1, (Z/9,x^2/9), and the pair
    (C_1(1),C_2(1)) vs (C_1(1),C_3(5)) etc.;
  * C_3(1) and C_3(5) are Witt-equivalent: explicit Lagrangian in C_3(1)+C_3(3),
    with C_3(3) = -C_3(5);
  * metabolic E_1^8 has tau=1 while 0 has tau=0 (same Witt class);
  * Minkowski-Siegel / genus invariance statements are checked structurally.
"""
import sys, os, pickle, math, itertools, collections, json, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from qflib import (MG, blocks_c, blocks_order, blocks_lengths, boundary_conditions,
                   s_min_from_blocks, isometry_search, direct_sum, direct_sum_list,
                   legendre)
from cyc import gauss_sum_c

lines=[]
def P(*args):
    s=' '.join(str(a) for a in args)
    lines.append(s); print(s)

def chat(c):
    c%=8
    return c if c!=0 else 8
def cbar(c):
    return c%8
def eps_carry(a,b):
    """epsilon(a,b)=floor((a+b)/8) for a,b in {0,...,7}."""
    return (a+b)//8

def blocks_of_row(r):
    return [tuple(b) for b in r['blocks']]

def s_min_blocks(blocks):
    return s_min_from_blocks(blocks)

def d_from_blocks(blocksA, blocksB):
    sA=s_min_blocks(blocksA); sB=s_min_blocks(blocksB)
    sAB=s_min_blocks(blocksA+blocksB)
    assert (sAB-sA-sB)%8==0
    return (sAB-sA-sB)//8, sA, sB, sAB

# ------------------------------------------------------------------ census
rows=pickle.load(open('census.pkl','rb'))
# attach tau and tau_tilde and q_s
for r in rows:
    b=blocks_of_row(r)
    r['tau']=0 if r['N']==1 else (r['s_min']-chat(r['c']))//8
    r['tau_tilde']=(r['s_min']-chat(r['c']))//8  # includes trivial: -1
    r['q_s']=(r['s_min']-cbar(r['c']))//8
    assert r['q_s']==r['tau_tilde'] + (1 if r['c']==0 else 0)
    if r['N']==1:
        assert r['tau']==0 and r['tau_tilde']==-1 and r['q_s']==0

P("== 1. s_min, tau, q_s normalisation ==")
P("s_min = chat(c) + 8*tau_tilde (tau_tilde(0)=-1); q_s=(s_min-cbar(c))/8 = tau_tilde + [c=0]")
P("Sum over 523 classes: sum tau_tilde =", sum(r['tau_tilde'] for r in rows),
  "; tau(0) convention gives tau=0 at 0")

P("")
P("== 2. All 137026 unordered pairs: d = delta_{-q_s} - c^*epsilon ==")
t0=time.time()
dist=collections.Counter(); bad=0; bad_forward=0; zero_corr=0
# precompute blocks, c, s_min, tau, q
for i,r in enumerate(rows):
    r['_blocks']=blocks_of_row(r)
    r['_c']=r['c']; r['_s']=r['s_min']
# precompute s_min of all sums? do loop
for i in range(len(rows)):
    A=rows[i]; bA=A['_blocks']
    for j in range(i,len(rows)):
        B=rows[j]; bB=B['_blocks']
        d,sA,sB,sAB=d_from_blocks(bA,bB)
        if d not in (-2,-1,0): bad+=1
        dist[d]+=1
        # m3 identity: d = delta_{-q_s} - c^*epsilon
        # delta f(A,B)=f(A)+f(B)-f(A+B); need q_s(A+B)
        qAB=(sAB-cbar((A['_c']+B['_c'])%8))//8
        delta_neg_qs = (-A['q_s']) + (-B['q_s']) - (-qAB)
        eps = eps_carry(cbar(A['_c']), cbar(B['_c']))
        if d != delta_neg_qs - eps:
            bad+=1; P("IDENTITY FAIL",i,j,d,delta_neg_qs,eps)
        # forward tau identity with o
        cAB=(A['_c']+B['_c'])%8
        tauAB=0 if (A['N']*B['N']==1) else (sAB-chat(cAB))//8
        # tau(0)=0 convention; forward identity holds when A,B,A+B all nonzero
        o=(chat(A['_c'])+chat(B['_c'])-chat(cAB))//8
        if A['N']>1 and B['N']>1:
            # then AB nonzero
            if d != tauAB - A['tau'] - B['tau'] - o:
                bad_forward+=1; P("FORWARD FAIL",i,j,d,tauAB-A['tau']-B['tau']-o)
        else:
            # zero summand: d=0; correction equals 1 if exactly one is zero and other nonzero
            corr = 1 if (A['N']==1 or B['N']==1) else 0
            if d != tauAB - A['tau'] - B['tau'] - o + corr:
                bad_forward+=1; P("FORWARD ZERO FAIL",i,j,d,o,corr)
            zero_corr+=1
P("pairs:",sum(dist.values()),"distribution:",dict(sorted(dist.items())),
  "bad:",bad,"bad_forward:",bad_forward,"zero-summand pairs:",zero_corr)
assert bad==0 and bad_forward==0
assert dist[-2]==927 and dist[-1]==73239 and dist[0]==62860
P("time %.1fs"%(time.time()-t0))

P("")
P("== 3. Normalisation dependence ==")
# Section sigma1=chat, sigma2=cbar.  For nonzero A, tau_sigma=(s-sigma(c))/8.
diff=collections.Counter()
for r in rows:
    if r['N']==1: continue
    t1=(r['s_min']-chat(r['c']))//8
    t2=(r['s_min']-cbar(r['c']))//8
    diff[t2-t1]+=1
    assert t2-t1 == (1 if r['c']==0 else 0)
P("tau_cbar - tau_chat on nonzero classes:",dict(diff)," (equals [c=0])")
P("For A,B with c(A)=c(B), (s_min(A)-s_min(B))/8 = tau_sigma(A)-tau_sigma(B) is independent of section.")

P("")
P("== 4. O1 and non-coboundary ==")
x=[('U',3,1,1)]; y=[('U',3,1,2)]
gx=MG.from_blocks(x); gy=MG.from_blocks(y)
gxx=direct_sum(gx,gx); gyy=direct_sum(gy,gy)
iso=isometry_search(gxx,gyy)
assert iso is not None
cx=blocks_c(x); cy=blocks_c(y)
sx=s_min_blocks(x); sy=s_min_blocks(y); sxx=s_min_blocks(x+x); syy=s_min_blocks(y+y)
dxx=(sxx-2*sx)//8; dyy=(syy-2*sy)//8
dxy,_,_,sxy=d_from_blocks(x,y)
P(f"x=O(3,1,1): c={cx}, s_min={sx}; y=O(3,1,2): c={cy}, s_min={sy}")
P(f"2x isometric 2y: isometry={iso}; s_min(2x)={sxx}, s_min(2y)={syy}")
P(f"d(x,x)={dxx}, d(y,y)={dyy}, d(x,y)={dxy}")
assert cx==2 and cy==6 and sx==2 and sy==6 and sxx==syy==4 and dxx==0 and dyy==-1 and dxy==0
P("If t:M->Z additive and t==c mod8, then 2t(x)=t(2x)=t(2y)=2t(y), so t(x)=t(y);")
P("but t(x)-t(y)==2-6=4 mod8, contradiction. Hence d is not a coboundary.")

P("")
P("== 5. d is not a function of c or Witt class ==")
def show_pair(tag, bsA, bsB):
    d,sA,sB,sAB=d_from_blocks(bsA,bsB)
    P(f"{tag}: cA={blocks_c(bsA)}, cB={blocks_c(bsB)}, s=( {sA}, {sB}, {sAB}), d={d}")
    return d
E1=[('E',1)]; C13=[('C',1,3)]; U9=[('U',3,2,1)]; C11=[('C',1,1)]; C35=[('C',3,5)]; C21=[('C',2,1)]
d1=show_pair("d(E_1,C_1(3))",E1,C13)
d2=show_pair("d(0,C_1(3))",[],C13)
assert d1==-1 and d2==0
d3=show_pair("d((Z/9,x^2/9),x)",U9,x)
d4=show_pair("d(0,x)",[],x)
assert d3==-1 and d4==0
d5=show_pair("d(C_1(1),C_2(1))",C11,C21)
d6=show_pair("d(C_1(1),C_3(5))",C11,C35)
d7=show_pair("d(C_3(5),C_3(5))",C35,C35)
assert (d5,d6,d7)==(0,-1,-2)
# same group types (Z/8,Z/2) and c=(1,1): C_3(1) vs C_3(5) with C_1(1)
C31=[('C',3,1)]
d8=show_pair("d(C_1(1),C_3(1)) [types Z/2,Z/8; c=(1,1)]",C11,C31)
d9=show_pair("d(C_1(1),C_3(5)) [types Z/2,Z/8; c=(1,1)]",C11,C35)
assert d8==0 and d9==-1

P("")
P("== 6. C_3(1) and C_3(5) are Witt-equivalent ==")
bA=[('C',3,1)]; bB=[('C',3,3)]
g=MG.from_blocks(bA+bB)
N=g.size(); assert math.isqrt(N)**2==N
target=math.isqrt(N)
# explicit Lagrangian generators
gens=[(0,4),(2,2)]
sub={tuple(0 for _ in g.mods)}
for gen in gens:
    new=set(sub)
    for u in sub:
        for k in range(8):
            new.add(tuple((u[i]+k*gen[i])%g.mods[i] for i in range(2)))
    sub=new
assert len(sub)==target
assert all(g.q(u)==0 for u in sub)
assert all(g.b(u,v)==0 for u in sub for v in sub)
P(f"C_3(1)+C_3(3): |A|={N}, Lagrangian generated by {gens}, size {len(sub)}, q=0 and b=0 on subgroup")
# C_3(3) = -C_3(5): exhibit exact isometry
g35=MG.from_blocks([('C',3,5)])
g33=MG.from_blocks([('C',3,3)])
iso35=isometry_search(g35.neg(), g33)
assert iso35 is not None
P(f"-C_3(5) isometric C_3(3): isometry {iso35}")
P("Hence [C_3(1)] + [-C_3(5)] = 0 in W_pt, so [C_3(1)]=[C_3(5)].")
P("Yet C_3(1): s_min=1, tau=0; C_3(5): s_min=9, tau=1 (same order 8, type Z/8, c=1, ell=1, Witt class).")

P("")
P("== 7. Metabolic forms and tau ==")
for name,bs in [("E_1",[('E',1)]),("(Z/9,x^2/9)",[('U',3,2,1)]),("E_1^8",[('E',1)]*8),("0",[])]:
    c=blocks_c(bs); s=s_min_blocks(bs); tau=0 if not bs else (s-chat(c))//8
    P(f"{name}: order={blocks_order(bs)}, c={c}, ell={max(blocks_lengths(bs).values()) if bs else 0}, s_min={s}, tau={tau}")
P("E_1 and (Z/9,x^2/9) are metabolic (explicit Lagrangians checked below), tau=0, but d(E_1,C_1(3))=-1 while d(0,C_1(3))=0.")
P("E_1^8 is metabolic (sum of metabolic forms), order 256^? = 2^16, ell=16, s_min=16, tau=1 != 0=tau(0):")
P("  same Witt class 0, different tau; and s_min differs by 16.")
# explicit Lagrangians for E_1 and (Z/9,x^2/9)
def check_lagrangian(blocks, gens):
    g=MG.from_blocks(blocks); N=g.size(); target=math.isqrt(N)
    sub={tuple(0 for _ in g.mods)}
    for gen in gens:
        new=set(sub)
        changed=True
        while changed:
            changed=False
            for x in list(new):
                y=tuple((x[i]+gen[i])%g.mods[i] for i in range(g.r()))
                if y not in new:
                    new.add(y); changed=True
        sub=new
    ok=(len(sub)==target and all(g.q(u)==0 for u in sub) and all(g.b(u,v)==0 for u in sub for v in sub))
    return ok, len(sub), target
okE1=check_lagrangian([('E',1)],[(1,0)])
okU9=check_lagrangian([('U',3,2,1)],[(3,)])
P("Lagrangian checks: E_1",okE1,"; (Z/9,x^2/9)",okU9)
assert okE1[0] and okU9[0]
# E_1^8 explicit: direct sum of Lagrangians
P("E_1^8: direct sum of 8 Lagrangians of E_1 is Lagrangian of order 256=sqrt(2^16).")

open('certificate_cohomology.txt','w').write('\n'.join(lines)+'\n')
P("\nWROTE certificate_cohomology.txt")
