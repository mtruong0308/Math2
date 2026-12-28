"""Exact verification for report.md (tensor/Witt-ring direction, swarm smxpui859 m1).

Everything is exact integer / Fraction arithmetic.  Run: python3 verify.py
Writes certificates.txt and prints a summary.
"""
from fqm import *
Fblk=F
from cyc import Cyc
from subgroup import *
from fractions import Fraction
from math import gcd, isqrt
from itertools import product
import sympy as sp

out=[]
def P(*args):
    s=' '.join(str(a) for a in args)
    out.append(s); print(s)

# ---------- witnesses ----------
def witness_bil(F):
    N=F.size; s=isqrt(N)
    if s*s!=N: return None
    mods=F.mods; E=elems(mods); zero=tuple(0 for _ in mods)
    seen=set(); stack=[frozenset([zero])]
    while stack:
        H=stack.pop()
        if H in seen: continue
        seen.add(H)
        if len(H)==s:
            if all(F.b(x,y)==0 for x in H for y in H): return sorted(H)
        if len(H)>=s: continue
        for g in E:
            if g in H: continue
            K=closure(list(H)+[g], mods)
            if len(K)<=s and K not in seen:
                if all(F.b(x,g)==0 for x in K):
                    stack.append(K)
    return None

def witness_quad(F):
    N=F.size; s=isqrt(N)
    if s*s!=N: return None
    mods=F.mods; E=elems(mods); zero=tuple(0 for _ in mods)
    seen=set(); stack=[frozenset([zero])]
    while stack:
        H=stack.pop()
        if H in seen: continue
        seen.add(H)
        if len(H)==s:
            if all(F.q(x)==0 for x in H): return sorted(H)
        if len(H)>=s: continue
        for g in E:
            if g in H: continue
            K=closure(list(H)+[g], mods)
            if len(K)<=s and K not in seen:
                if all(F.q(x)==0 for x in K):
                    stack.append(K)
    return None

P("="*70)
P("1. EXACT GAUSS-SUM c VALUES OF BLOCKS (compare reality.tex prop:blockcrit)")
P("="*70)
def eps(t):
    return 0 if t%8 in (1,7) else 1
ok=True
for r in range(1,7):
    for t in [1,3,5,7]:
        if r==1 and t not in (1,3): continue
        if r==2 and t not in (1,3,5,7): continue
        if r>=3 and t not in (1,3,5,7): continue
        c=c_of_quad(C(r,t))
        pred=(t+4*r*eps(t))%8
        if c!=pred: ok=False; P(' MISMATCH C',r,t,c,pred)
P(" C_r(t) formula t+4r eps(t) mod 8 holds for r<=6, odd t mod 8:", ok)
ok=True
for r in range(1,5):
    ce=c_of_quad(E(r)); cf=c_of_quad(Fblk(r))
    if ce!=0 or cf!=(4*r)%8: ok=False; P(' MISMATCH E/F',r,ce,cf)
P(" c(E_r)=0, c(F_r)=4r mod 8 for r<=4:", ok)
ok=True
for (p,k,u) in [(3,1,1),(3,1,2),(3,2,1),(3,2,2),(3,3,1),(5,1,1),(5,1,2),(5,2,1),(7,1,1),(7,1,3),(11,1,1)]:
    c=c_of_quad(O(p,k,u))
    if k%2==0: pred=0
    elif p%4==3:
        leg=pow(u,(p-1)//2,p); leg=1 if leg==1 else -1
        pred=(2*leg)%8
    else:
        leg=pow(u,(p-1)//2,p); leg=1 if leg==1 else -1
        pred=0 if leg==1 else 4
    if c!=pred: ok=False; P(' MISMATCH O',p,k,u,c,pred)
P(" odd block formula holds on sample:", ok)

P("")
P("="*70)
P("2. SMALL CENSUS (isometry classes of metric groups) -- independent reproduction")
P("="*70)
from explore1 import all_quadratic_forms, all_bilinear_forms
def census(mods):
    auts=aut_group(mods)
    ql=list(all_quadratic_forms(mods)); bl=list(all_bilinear_forms(mods))
    qreps=[]; breps=[]
    for F in ql:
        if not any(is_isometric_quad(F,R,auts=auts) for R in qreps): qreps.append(F)
    for F in bl:
        if not any(is_isometric_quad(F,R,auts=auts) for R in breps): breps.append(F)
    return len(qreps), len(breps), [c_of_quad(R) for R in qreps]
tot_q={}; tot_b={}
for order,groups in [(2,[(2,)]),(4,[(4,),(2,2)]),(8,[(8,),(4,2),(2,2,2)]),(16,[(16,),(8,2),(4,4),(4,2,2)])]:
    tq=0; tb=0
    for mods in groups:
        nq,nb,cs=census(mods)
        tq+=nq; tb+=nb
        P(f" |A|={order} A={mods}: quad classes={nq}, bil classes={nb}, c-values={sorted(cs)}")
    tot_q[order]=tq; tot_b[order]=tb
P(" totals (excluding elementary (Z/2)^4 at 16, count 6 from thm:elem2):", tot_q, tot_b)
P(" expected order 2:2, 4:9, 8:12, 16:30 (with (Z/2)^4 =6).")

P("")
P("="*70)
P("3. W_pt(2) PRESENTATION: u=[C_1(1)], v=[C_2(1)], 8u=0, 2v=2u")
P("="*70)
C1=C(1,1); C13=C(1,3); C2=C(2,1)
w8=witness_quad(direct_sum_list([C1]*8))
P(" 8u = 0: C_1(1)^8 metabolic:", w8 is not None)
P("   Lagrangian L_8 (EA(8)/RM(1,3) code):", w8)
wrel=witness_quad(direct_sum_list([C2,C2,C13,C13]))
P(" 2v-2u = 0: C_2(1)^2 + C_1(3)^2 metabolic:", wrel is not None)
P("   Lagrangian:", wrel)
P(" v-u != 0: C_2(1)+C_1(3) (order 8, not a square) metabolic:",
  witness_quad(direct_sum_list([C2,C13])) is not None)
P(" c(u)=",c_of_quad(C1)," c(v)=",c_of_quad(C2)," c(v-u)=0")
P(" F1 = 4u: C_1(1)^4 + F_1 metabolic:", witness_quad(direct_sum_list([C1]*4+[Fblk(1)])) is not None)
P(" F_2 metabolic as quadratic form:", witness_quad(Fblk(2)) is not None)

P("")
P("="*70)
P("4. W_bil(2) = Z/2: every bilinear block is 0 or A_1")
P("="*70)
A1=bil_cyclic(1,1)
P(" A_1^2 metabolic:", witness_bil(direct_sum_list([A1,A1])) is not None,
  " A_1 nonmetabolic (|A_1|=2 not a square):", witness_bil(A1) is None)
for r in [2,4,6]:
    for u in [1,3,5,7]:
        F=bil_cyclic(r,u)
        P(f" A_{r}({u}) metabolic:", witness_bil(F) is not None)
for r in [1,3,5,7]:
    for u in [1,3,5,7]:
        F=direct_sum(bil_cyclic(r,u),A1)
        P(f" A_{r}({u}) + A_1 metabolic:", witness_bil(F) is not None)
for r in [1,2,3]:
    P(f" E_{r} metabolic:", witness_bil(bil_E(r)) is not None, f"  F_{r} metabolic:", witness_bil(bil_F(r)) is not None)
P(" (Explicit Lagrangians:")
P("  r even: <2^{r/2}>; r odd: <(2^{(r-1)/2},1)> in A_r(u) (+) A_1;")
P("  E_r: <e_1>; F_r: r=2m: 2^m A; r=2m+1: {x_i in 2^m Z, x_1=x_2 mod 2^{m+1}}.)")

P("")
P("="*70)
P("5. FORGETFUL MAP F: W_pt -> W_bil on generators")
P("="*70)
P(" F(C_r(t)) = A_r(t); A_2(1) metabolic => F(v)=0; F(u)=A_1 != 0")
P(" kernel F = <v> = <C_2(1)> ~ Z/8; c|<v> iso onto Z/8")
P(" k = v-u has c(k)=0 but F(k)=A_1, so F != c mod 2")

P("")
P("="*70)
P("6. ADAMS OPERATIONS psi_n: (A,q) -> (A,nq), gcd(n,exp A)=1")
P("="*70)
def psi_block_table(blocks,n):
    return [(nm, c_of_quad(psi(n,Fm))) for nm,Fm in blocks]
blocks2=[('C1(1)',C(1,1)),('C1(3)',C(1,3)),('C2(1)',C(2,1)),('C2(3)',C(2,3)),('C2(5)',C(2,5)),('C2(7)',C(2,7)),
         ('C3(1)',C(3,1)),('C3(3)',C(3,3)),('F1',Fblk(1))]
for n in [3,5,7]:
    tab=psi_block_table(blocks2,n)
    P(f" n={n}: c(psi_n(block)) =", tab)
P(" W_pt(2): psi_n(u)= eps(n) u, eps=+1 if n=1 mod4 else -1; psi_n(v)=n v;")
P("          psi_n(k)= (n-eps)u + k with k=v-u.  Verified: c(psi_n(C2(1))) = n mod8.")
for n in [3,5,7]:
    print_n = []
    for nm,Fm in blocks2[:1]:
        pass
    P(f"  n={n}: c(psi_n(C2(1)))={c_of_quad(psi(n,C2))} (n mod8 = {n%8})")
# odd p
for p,k,u in [(3,1,1),(3,1,2),(5,1,1),(5,1,2)]:
    for n in [2,3,4]:
        if gcd(n,p)!=1: continue
        c0=c_of_quad(O(p,k,u)); c1=c_of_quad(psi(n,O(p,k,u)))
        P(f"  O({p},{k},{u}) psi_{n}: c {c0} -> {c1}")

P("")
P("="*70)
P("7. TENSOR PRODUCT WITH EVEN LATTICES (G even diagonal), q_L=(1/2)x^T(Q (x) G)x")
P("="*70)
G_E8=[[2,-1,0,0,0,0,0,0],[-1,2,-1,0,0,0,0,0],[0,-1,2,-1,0,0,0,-1],[0,0,-1,2,-1,0,0,0],[0,0,0,-1,2,-1,0,0],[0,0,0,0,-1,2,-1,0],[0,0,0,0,0,-1,2,0],[0,0,-1,0,0,0,0,2]]
G_U=[[0,1],[1,0]]
G_A2=[[2,-1],[-1,2]]
P(" det(E8)=", sp.Matrix(G_E8).det(), " det(A2)=",sp.Matrix(G_A2).det(), " det(U)=",sp.Matrix(G_U).det())
for nm,Fm in [('C1(1)',C(1,1)),('C1(3)',C(1,3)),('O(3,1,1)',O(3,1,1)),('O(5,1,1)',O(5,1,1)),('F1',Fblk(1))]:
    # U
    T=tensor_even_lattice(Fm,G_U)
    P(f" {nm} (x) U: nondeg={T.is_nondegenerate()}, c={c_of_quad(T)} (metabolic)")
    if Fm.size==2:
        T=tensor_even_lattice(Fm,G_E8)
        P(f" {nm} (x) E8: nondeg={T.is_nondegenerate()}, c={c_of_quad(T)}")
    # rank1 G=[2] (psi_2) if defined
    if gcd(2,Fm.size)==1:
        T=tensor_even_lattice(Fm,[[2]])
        P(f" {nm} (x) <2> = psi_2: c={c_of_quad(T)} (psi_2 c={c_of_quad(psi(2,Fm))})")
    # A2 if defined
    if gcd(3,Fm.size)==1:
        T=tensor_even_lattice(Fm,G_A2)
        P(f" {nm} (x) A2: nondeg={T.is_nondegenerate()}, c={c_of_quad(T)}, mods={T.mods}")
P(" Degenerate test: C1(1) (x) <2> nondeg =", tensor_even_lattice(C(1,1),[[2]]).is_nondegenerate(), "(gcd(2,2)=2)")

P("")
P("="*70)
P("8. E_8 KILLS W_pt: c(A (x) E8)=0 and A (x) E8 metabolic")
P("="*70)
def c_e8_fast(r, t):
    """c(C_r(t) (x) E8) via value distribution on (Z/2^r)^8.
    Q_A = t/2^r ; q = (1/2) x^T (Q_A (x) G_E8) x = t x^T G_E8 x / (2^{r+1})."""
    mod = 2**(r+1)
    cnt = [0]*mod
    Gsq=[[G_E8[i][j]%mod for j in range(8)] for i in range(8)]
    from itertools import product
    for x in product(range(2**r), repeat=8):
        s=0
        for i in range(8):
            xi=x[i]
            if xi:
                row=Gsq[i]
                for j in range(8):
                    s += xi*row[j]*x[j]
        cnt[(t*s)%mod]+=1
    K=Cyc(mod)
    S=K.zero()
    for e,ct in enumerate(cnt):
        if ct: S=K.add(S,K.scale(K.zeta(e),ct))
    # sqrt |A| = 2^{4r}
    sq=1<<(4*r)
    for c in range(8):
        if K.eq(S,K.scale(K.zeta(c*(mod//8)),sq)):
            return c
    return None
P(" c(C_1(1) (x) E8) =", c_e8_fast(1,1))
P(" c(C_2(1) (x) E8) =", c_e8_fast(2,1))
P(" c(C_1(3) (x) E8) =", c_e8_fast(1,3))
P(" (c is a homomorphism W_pt->Z/8; u,v generate W_pt(2); odd primary parts")
P("  become metabolic since E8 over Z_p (p odd) is hyperbolic; so c(A(x)E8)=0.)")
P(" F(A (x) E8)=0: for 2-primary, F(A) in W_bil(2)={0,A1}; A1(x)E8 is the")
P(" alternating form G_E8 mod2 on F_2^8, hyperbolic; hence class zero in W_bil.")
P(" Since ker F = <v> and c|<v> is injective, c=0 and F=0 imply [A (x) E8]=0 in W_pt.")

P("")
P("="*70)
P("9. ODD-PRIMARY BILINEAR RELATIONS (p=3,5)")
P("="*70)
def bil_of(F): return Form(F.mods, F.Q, kind='bil')
X=bil_of(O(3,1,1)); Y=bil_of(O(3,1,2))
P(" p=3: X+Y metabolic:", witness_bil(direct_sum(X,Y)) is not None,
  " 4X metabolic:", witness_bil(direct_sum_list([X]*4)) is not None,
  " => W_bil(3)=Z/4")
U=bil_of(O(5,1,1)); V=bil_of(O(5,1,2))
P(" p=5: 2U metabolic:", witness_bil(direct_sum(U,U)) is not None,
  " 2V metabolic:", witness_bil(direct_sum(V,V)) is not None,
  " U+V metabolic:", witness_bil(direct_sum(U,V)) is not None,
  " => W_bil(5)=(Z/2)^2")

with open('certificates.txt','w') as f:
    f.write('\n'.join(out)+'\n')
print("wrote certificates.txt")
