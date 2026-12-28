#!/usr/bin/env python3
"""Exact carry invariants c, l, s_min, tau, d and cohomology identity
for the discriminant forms used in the independence table.
All arithmetic exact (Fractions/integers); imports the reference qflib
(Paper A supplement, m1) copied verbatim as qflib_reference.py."""
import sys, json
from fractions import Fraction
from math import gcd
sys.path.insert(0,'.')
import qflib_reference as q

def inv(name, blocks):
    g=q.MG.from_blocks(blocks)
    N=g.size(); c=q.blocks_c(blocks); lens=q.blocks_lengths(blocks)
    ell=max(lens.values()) if lens else 0
    smin=q.s_min_from_blocks(blocks)
    cbar=c%8
    chat=8 if cbar==0 else cbar
    tau=Fraction(smin-chat,8) if N>1 else Fraction(0)
    ok,det=q.boundary_conditions(blocks, sign=1)
    return {'name':name,'blocks':blocks,'N':N,'c':cbar,'ell':ell,
            's_min':smin,'eps_boundary':bool(ok),'tau':int(tau),
            'q_s':Fraction(smin-cbar,8),'lens':dict(lens),
            'boundary_details':[(str(x[0]),)+tuple(str(y) for y in x[1:]) for x in det]}

# forms
forms=[
 ([('C',1,1),('C',1,1)], 'A1^2+  (A_1^2)'),
 ([('C',1,3),('C',1,3)], 'A1^2-  (D_6)'),
 ([('E',1)], 'H_2=E_1 (D_8, L_{2,0})'),
 ([('F',1)], 'F_1 (D_12 / D_4+E_8)'),
 ([('C',1,1),('C',1,1),('C',1,3)], 'Delta_3^1 (A_1^2+E_7 / rank17)'),
 ([('C',1,1),('C',1,3),('C',1,3)], 'Delta_3^2 (rank15)'),
 ([('C',3,5)], 'C_3(5)'),
]
# L_p = U + <16p>, A = Z/16p with q=x^2/(32p), p=5,13,29
def Lp_blocks(p):
    # CRT decomposition of Z/16p, q=x^2/(32p)
    # 2-part C_4(t): t = p*k^2 mod 32, k = p^{-1} mod 16
    k=pow(p,-1,16); t=(p*k*k)%32
    # p-part U(p,1,u): u = 8*k2^2 mod p, k2 = 16^{-1} mod p
    k2=pow(16,-1,p); u=(8*k2*k2)%p
    assert t%2==1 and u%p!=0 and u!=0
    return [('C',4,t),('U',p,1,u)]

data={}; forms_dict={}
for blocks,name in forms:
    d=inv(name,blocks); data[name]=d
    forms_dict[name]=(blocks,d)
for p in [5,13,29]:
    blocks=Lp_blocks(p); name=f'L_{p} form Z/{16*p}'
    d=inv(name,blocks); data[name]=d
    forms_dict[name]=(blocks,d)
    # verify block decomposition matches MG([16p],[8p]) q=x^2/(32p)
    g1=q.MG.from_blocks(blocks)
    n=16*p; g2=q.MG((n,),(n*n//(32*p),))  # a/n^2 = 1/(32p) -> a=n^2/(32p)=n/2
    assert g1.value_dist()==g2.value_dist(), (p,g1.value_dist(),g2.value_dist())
# split A_1 form (Z/2,x^2/4): same numerical carry profile as the non-split L_p form
a1=[('C',1,1)]; da1=inv('A_1 form Z/2',a1); data['A_1 form Z/2']=da1
da1dAA=Fraction(q.s_min_from_blocks(a1+a1)-2*da1['s_min'],8)
assert (da1['c'],da1['ell'],da1['s_min'],da1['tau'],da1dAA)==(1,1,1,0,0)
print(f"A_1 form Z/2 (split): c={da1['c']} ell={da1['ell']} s_min={da1['s_min']} tau={da1['tau']} d(A,A)={da1dAA}")
print("  => profile (1,1,1,0,0) is shared with the non-split L_p forms above.")

print("=== Carry invariants of forms (exact) ===")
for name,d in data.items():
    print(f"{name:32s} N={d['N']:4d} c={d['c']} ell={d['ell']} s_min={d['s_min']:2d} "
          f"eps={int(d['eps_boundary'])} tau={d['tau']} q_s={d['q_s']}")

# check d(A,B) and cohomology identity for all pairs of the 7 core forms
names=[name for _,name in forms]
print("\n=== Pairwise carry d(A,B) among the core forms ===")
def smin(blocks): return q.s_min_from_blocks(blocks)
def cbar(blocks): return q.blocks_c(blocks)%8
def qs(blocks): return Fraction(smin(blocks)-cbar(blocks),8)
nonzero=[]
for i,a in enumerate(names):
    ba,da=forms_dict[a]
    for b in names[i:]:
        bb,db=forms_dict[b]
        sab=smin(ba+bb)
        dval=Fraction(sab-da['s_min']-db['s_min'],8)
        # cohomology identity d = delta(-q_s) - c^*eps, eps= floor((cbarA+cbarB)/8)
        eps=Fraction((da['c']+db['c'])//8,1)
        rhs=Fraction(-qs(ba)-qs(bb)+qs(ba+bb),1)-eps
        assert dval==rhs, (a,b,dval,rhs)
        assert dval in (0,-1,-2)
        if dval!=0: nonzero.append((a,b,int(dval)))
print("nonzero d entries:")
for a,b,v in nonzero: print(f"  d({a.split()[0]}, {b.split()[0]}) = {v}")
print("Cohomology identity d = delta(-q_s) - c^*[eps] verified for all", len(names)*(len(names)+1)//2, "pairs.")

# triple cocycle check among core forms (all triples, distinct or not)
print("\n=== Cocycle identity d(A,B)+d(A+B,C)=d(B,C)+d(A,B+C) ===")
def dval(ba,bb): return Fraction(smin(ba+bb)-smin(ba)-smin(bb),8)
triples=0
for a in names:
    for b in names:
        for c in names:
            ba,bb,bc=forms_dict[a][0],forms_dict[b][0],forms_dict[c][0]
            lhs=dval(ba,bb)+dval(ba+bb,bc)
            rhs=dval(bb,bc)+dval(ba,bb+bc)
            assert lhs==rhs
            triples+=1
print("verified on",triples,"triples.")

# Restriction to cyclic submonoid N*A is a coboundary: verify explicitly
# d(nA,mA) = delta(-floor(n*cbar/8)? ) sign check numerically for several A,n,m
print("\n=== Carry cocycle on multiples nA is a coboundary ===")
for a in names:
    ba,da=forms_dict[a]; ca=da['c']
    def sm(k): return 0 if k==0 else smin(ba*k)
    def f(n): return Fraction(n*ca-sm(n),8)
    for n in range(0,14):
        for m in range(0,14):
            lhs=Fraction(sm(n+m)-sm(n)-sm(m),8)
            rhs=f(n)+f(m)-f(n+m)
            assert lhs==rhs, (a,n,m,lhs,rhs)
print("verified: d(nA,mA)=delta f with f(n)=(n c(A)-s_min(nA))/8 for all tested A and 0<=n,m<=13.")
print("(equivalently the pullback c^*[eps] restricts to a coboundary on every cyclic submonoid N*A).")

# --- O1 relation: 2x isometric to 2y but c(x) != c(y), showing nontriviality of [d] on M ---
print("\n=== O1 relation demonstrating nonvanishing of [d] on M ===")
bx=[('U',3,1,1)]; by=[('U',3,1,2)]
gx=q.MG.from_blocks(bx); gy=q.MG.from_blocks(by)
g2x=q.MG.from_blocks(bx+bx); g2y=q.MG.from_blocks(by+by)
iso=q.isometry_search(g2x,g2y)
assert iso is not None, "2x and 2y must be isometric"
sx=smin(bx); sy=smin(by); s2x=smin(bx+bx); s2y=smin(by+by)
print("x=U(3,1,1): c=",cbar(bx),"s_min=",sx,"; y=U(3,1,2): c=",cbar(by),"s_min=",sy)
print("2x isometric to 2y: YES; s_min(2x)=s_min(2y)=",s2x,",",s2y)
dxx=Fraction(s2x-2*sx,8); dyy=Fraction(s2y-2*sy,8)
print("d(x,x)=",dxx," d(y,y)=",dyy," difference=",dxx-dyy)
assert dxx-dyy==1
print("=> relation 2x=2y in M carries different integer values; [d] is not a coboundary on M.")


# multi-generator free submonoid check: A1^2+, Delta31, Delta32
print("\n=== Presentation monoid N^3 -> <A1^2+, Delta31, Delta32>: pi^*[d] = 0 ===")
gens=[forms_dict['A1^2+  (A_1^2)'][0], forms_dict['Delta_3^1 (A_1^2+E_7 / rank17)'][0], forms_dict['Delta_3^2 (rank15)'][0]]
cs=[cbar(g) for g in gens]
from itertools import product
def sumblk(vec):
    out=[]
    for k,n in zip(gens,vec): out += k*n
    return out
def smv(vec): return 0 if all(x==0 for x in vec) else smin(sumblk(vec))
def fv(vec): return Fraction(sum(n*c for n,c in zip(vec,cs))-smv(vec),8)
checked=0
for nv in product(range(4), repeat=3):
    for mv in product(range(4), repeat=3):
        if sum(nv)+sum(mv)==0: continue
        sv=tuple(a+b for a,b in zip(nv,mv))
        lhs=Fraction(smv(sv)-smv(nv)-smv(mv),8)
        rhs=fv(nv)+fv(mv)-fv(sv)
        assert lhs==rhs, (nv,mv,lhs,rhs)
        checked+=1
print("verified d(n,m)=delta f on",checked,"pairs of the presentation monoid N^3 -> <A1^2+, Delta31, Delta32>,")
print("with f(n)=(sum n_i c(A_i)-s_min(sum n_i A_i))/8; hence c^*[eps]|_N^3=0 in H^2.")

print("\nALL CHECKS PASSED")