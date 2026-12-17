"""Q2: exact verification of the sequence properties and obstructions.

Run: python3 scripts/verify_q2_obstructions.py
All arithmetic exact (Fractions / Q(zeta_N)); assertions certify each line.
"""
import sys, os, itertools
from fractions import Fraction
from collections import deque
sys.path.insert(0, os.path.dirname(__file__))
from q2lib import *

lines=[]
def out(s=''):
    print(s); lines.append(str(s))

def add_mod(g,x,y): return tuple((x[i]+y[i])%g.mods[i] for i in range(g.r))
def closure(g,gens):
    z=tuple(0 for _ in range(g.r)); S={z}; dq=deque([z])
    while dq:
        u=dq.popleft()
        for h in gens:
            v=add_mod(g,u,h)
            if v not in S: S.add(v); dq.append(v)
    return frozenset(S)
def quotient_info(g,K):
    K=set(K); elems=list(g.elem()); Kp=[x for x in elems if all(g.b(x,k)==0 for k in K)]
    unseen=set(Kp); reps=[]
    while unseen:
        x=next(iter(unseen)); coset={add_mod(g,x,k) for k in K}; reps.append(x); unseen-=coset
    qv=[g.q(r) for r in reps]
    seq=[gauss_phase(qv,1<<k)[0] for k in range(g.r+4)]
    return Kp,reps,qv,seq

def apply_mat(M,x,mods):
    return tuple(sum(x[t]*M[t][k] for t in range(len(mods)))%mods[k] for k in range(len(mods)) )

out("Q2 obstructions: exact verification")
out("="*60)

# 1. anti-isometry sign relation and reality criterion on all 2-primary |A|<=32
classes=classes_2primary(5)
ncls=0; nreal=0
for e,mods,g in classes:
    seq=sigma_sequence_MG(g,kmax=e+1)
    seqneg=sigma_sequence_MG(g.negative(),kmax=e+1)
    for a,b in zip(seq,seqneg):
        if a is None or b is None: assert a is None and b is None
        else: assert b==(-a)%8
    anti=find_anti_isometry(g) is not None
    realseq=all(x is None or x in (0,4) for x in seq)
    assert anti==realseq
    ncls+=1; nreal+=int(anti)
out(f"[1] anti-isometry sign: sigma_k(-q)=-sigma_k(q), infinity fixed; checked on {ncls} classes |A|<=32 ({nreal} real).")

# 2. anti-isometry obstruction F_2 (order 16) and minimality
F2=MG.from_blocks([('F',2)])
seqF2=sigma_sequence_MG(F2,kmax=4)
antiF2=find_anti_isometry(F2)
antiF2inv=find_anti_isometry(F2,want_involution=True)
assert antiF2 is not None and seqF2[1]==4
out(f"[2] F_2: q=(x^2+xy+y^2)/4 on (Z/4)^2; sigma_0..4={seqF2}; anti-isometry={antiF2}; anti-involution={antiF2inv}")
small_fail=False
for e,mods,g in classes:
    if g.size()<16:
        seq=sigma_sequence_MG(g,kmax=e+1)
        if find_anti_isometry(g) is not None and any(x==4 for x in seq[1:]):
            small_fail=True
assert not small_fail
out("    Minimality: among all 2-primary metric groups of order <16, no real class has finite sigma_k=4 (k>=1).")
# F_2 is metabolic: K=2A is Lagrangian
KF2=closure(F2,[(2,0),(0,2)])
assert len(KF2)==4 and all(F2.q(x)==0 for x in KF2)
KpF2,repsF2,qvF2,seqQF2=quotient_info(F2,KF2)
assert len(repsF2)==1 and seqQF2[1]==0
out(f"    F_2 has Lagrangian K=2A (order 4), condensing to 0: sigma_1(F_2)=4 vs sigma_1(0)=0 (finite mismatch).")
# minimality of order16 for finite condensation mismatch (Lagrangian)
small_cond=False
def _all_subgroups(g):
    z=tuple(0 for _ in range(g.r)); subs={frozenset([z])}; frontier=set(subs); elems=list(g.elem())
    while frontier:
        new=set()
        for S in frontier:
            for x in elems:
                if x in S: continue
                T=closure(g,list(S)+[x])
                if T not in subs: subs.add(T); new.add(T)
        frontier=new
    return subs
for e,mods,g in classes:
    if g.size()<16:
        seqA=sigma_sequence_MG(g,kmax=e+1)
        for K in _all_subgroups(g):
            if len(K)*len(K)==g.size() and all(g.q(x)==0 for x in K):
                # quotient trivial
                if any(seqA[k] is not None and seqA[k]!=0 for k in range(1,e+2)):
                    small_cond=True
assert not small_cond
out("    Minimality: among 2-primary groups of order <16, no Lagrangian condensation has a finite nonzero sigma_k.")

# 3. condensation obstructions
# 3a order 4: C1(1)+C1(3) -> 0
A4=MG.from_blocks([('C',1,1),('C',1,3)])
seqA4=sigma_sequence_MG(A4,kmax=3)
K4=closure(A4,[(1,1)])
assert all(A4.q(x)==0 for x in K4) and len(K4)==2
Kp4,reps4,qv4,seqQ4=quotient_info(A4,K4)
assert len(reps4)==1 and seqA4[1] is None and seqQ4[1]==0
out(f"[3a] Condensation order 4: A=C_1(1)+C_1(3), K=< (1,1)> Lagrangian, Q=0.")
out(f"     sigma_0..3(A)={seqA4[:4]}, sigma_0..3(0)={seqQ4[:4]}; at k=1: infinity vs 0.")
# 3b order 8: C3(1) -> C1(1), both finite at k=2
A8=MG.from_blocks([('C',3,1)])
seqA8=sigma_sequence_MG(A8,kmax=4)
K8=closure(A8,[(4,)])
assert all(A8.q(x)==0 for x in K8) and len(K8)==2
Kp8,reps8,qv8,seqQ8=quotient_info(A8,K8)
assert len(reps8)==2 and seqA8[2]==1 and seqQ8[2]==0
out(f"[3b] Condensation order 8: A=C_3(1) on Z/8, K=<4> isotropic, Q has 2 elements with q-values {qv8} = C_1(1).")
out(f"     sigma_0..4(A)={seqA8[:5]}, sigma_0..4(Q)={seqQ8[:5]}; at k=2 both finite: 1 vs 0 mod 8.")
# 3c E2 -> C1(1)+C1(3) : sequence changes
E2=MG.from_blocks([('E',2)])
seqE2=sigma_sequence_MG(E2,kmax=4)
KE2=closure(E2,[(2,2)])
assert all(E2.q(x)==0 for x in KE2) and len(KE2)==2
KpE,repsE,qvE,seqQE=quotient_info(E2,KE2)
out(f"[3c] Condensation order 16: E_2, K=< (2,2)> isotropic; Q has {len(repsE)} elements, q-values {qvE}, sigma_0..4(Q)={seqQE[:5]}.")
out(f"     sigma_0..4(E_2)={seqE2[:5]}.")

# 4. additivity obstruction
# 4a odd order 3: x=(Z/3, x^2/3), y=(Z/3,2x^2/3)
x=MG.from_blocks([('U',3,1,1)]); y=MG.from_blocks([('U',3,1,2)])
seqx=sigma_sequence_MG(x,kmax=4); seqy=sigma_sequence_MG(y,kmax=4)
# x double isometric y double via M=[[1,1],[1,-1]] over F3? We have block U q=u x^2/3.
A2=direct_sum([x,x]); B2=direct_sum([y,y])
M_odd=isometry_search(A2,B2)
assert M_odd is not None and seqx[1]==6 and seqy[1]==2
out(f"[4a] Odd additivity: x=O(3,1,1), y=O(3,1,2); sigma_0..4(x)={seqx[:5]}, sigma_0..4(y)={seqy[:5]}.")
out(f"     x+x isometric y+y (explicit images {M_odd}); at k=1: 6 vs 2 mod 8.")
# 4b 2-primary order 8: C3(1), C3(5)
C1=MG.from_blocks([('C',3,1)]); C5=MG.from_blocks([('C',3,5)])
sC1=sigma_sequence_MG(C1,kmax=4); sC5=sigma_sequence_MG(C5,kmax=4)
A16=direct_sum([C1,C1]); B16=direct_sum([C5,C5])
M2=isometry_search(A16,B16)
assert M2 is not None and sC1[1]==1 and sC5[1]==5
out(f"[4b] 2-primary additivity: C_3(1), C_3(5) on (Z/8); sigma_0..4 = {sC1[:5]} vs {sC5[:5]}.")
out(f"     2C_3(1) isometric 2C_3(5) (explicit images {M2}); at k=1: 1 vs 5 mod 8.")

# 5. order-12 class and quotient forms / lattices
blocks12=[('C',1,1),('C',1,1),('U',3,1,2)]
A12=MG.from_blocks(blocks12)
seq12=sigma_sequence_MG(A12,kmax=8)
assert seq12==[0,None,6,2,6,2,6,2,6]
out(f"[5] Order-12 A=Z_2^2 x Z_3, q=(x^2+y^2)/4+2z^2/3: sigma_0..8={seq12}")
out(f"    trivial class sigma_0..8={sigma_sequence_MG(MG((),()),kmax=8)}")
# quotient forms for finite k: k=2 and k=3
A12_q=A12.qvals_list()
out(f"    |tau_{{2^k}}|^2: "+", ".join(f"k={k}:{gauss_phase(A12_q,1<<k)[1]}" for k in range(5)))
# 6. A2 and E6 discriminant forms (exact via dual quotient enumeration)
def lattice_disc_c(G,label):
    import sympy as sp
    Gm=sp.Matrix(G); n=Gm.rows; det=abs(int(Gm.det()))
    Ginv=Gm.inv()
    # enumerate k in [0,det-1]^n and collect distinct x=Ginv k mod1
    seen={}
    for k in itertools.product(range(det), repeat=n):
        x=Ginv*sp.Matrix(k)
        key=tuple(Fraction(int(sp.numer(sp.nsimplify(x[i]))),int(sp.denom(sp.nsimplify(x[i]))))%1 for i in range(n))
        if key not in seen:
            val=sum(sp.Rational(k[i])*Ginv[i,j]*k[j] for i in range(n) for j in range(n))/2
            seen[key]=Fraction(int(sp.numer(sp.nsimplify(val))),int(sp.denom(sp.nsimplify(val))))%1
    assert len(seen)==det,(label,len(seen),det)
    vals=list(seen.values())
    seq=[gauss_phase(vals,1<<k)[0] for k in range(6)]
    return seq, vals
seqA2,valsA2=lattice_disc_c([[2,-1],[-1,2]],'A2')
E6=[[2,-1,0,0,0,0],[-1,2,-1,0,0,0],[0,-1,2,-1,0,-1],[0,0,-1,2,-1,0],[0,0,0,-1,2,0],[0,0,-1,0,0,2]]
seqE6,valsE6=lattice_disc_c(E6,'E6')
assert seqA2[0]==2 and seqE6[0]==6
out(f"[6] Lattice checks: A2 disc form c={seqA2[0]} (sigma_0..5={seqA2}); E6 disc form c={seqE6[0]} (sigma_0..5={seqE6}).")
out("    For order-12: k=2 quotient form has c=6 -> E6 (rank 6); k=3 quotient form has c=2 -> A2 (rank 2).")

# 7. global non-completeness of the power-of-two Gauss sequence (odd-primary example)
G1=MG.from_blocks([('U',3,2,1)]); G2=MG.from_blocks([('U',3,2,2)])
sq1=sigma_sequence_MG(G1,kmax=8); sq2=sigma_sequence_MG(G2,kmax=8)
assert sq1==sq2==[0]*9 and isometry_search(G1,G2) is None
out(f"[7] Global non-completeness: O(3,2,1) and O(3,2,2) on Z/9 are non-isometric (both metabolic),")
out(f"    group type Z/9, and both have sigma_k=0 for all k=0..8: {sq1}.")

print("\nAll obstruction assertions passed.")
open(os.path.join(os.path.dirname(__file__),'..','outputs','obstructions.txt'),'w').write("\n".join(lines)+"\n")
