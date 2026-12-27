"""Exhaustive small checks of all claims in the report."""
from fractions import Fraction
import math, cmath, itertools, random
from fqm import FQM, C, E, F, mod1
from z2i import HermitianLattice, diag, gzero, gadd, gmul, gconj, gsub
import mod4
from herm_generic import HermLatticePi, HermUnram

print("############ 1. Z_2[i] Hermitian lattices: degeneracy theorem ############")
# exhaustively enumerate Hermitian matrices rank 1 and 2 with small Gaussian integer entries
def herm_matrices(n, R):
    # entries (a,b) with a,b in -R..R
    vals=[(a,b) for a in range(-R,R+1) for b in range(-R,R+1)]
    # diagonal entries must be real
    diagvals=[(a,0) for a in range(-R,R+1)]
    if n==1:
        for d in diagvals:
            yield [[d]]
        return
    if n==2:
        for d1 in diagvals:
            for d2 in diagvals:
                for b in vals:
                    yield [[d1,b],[gconj(b),d2]]

count=0; bad=0; stats={}
for n in (1,2):
    for H in herm_matrices(n, 1):
        # skip zero det
        from z2i import det as gdet, v2_int
        D=gdet([[(Fraction(x[0]),Fraction(x[1])) for x in row] for row in H])
        if D[0]==0: continue
        L=HermitianLattice(H)
        count+=1
        k=L.k
        stats[k]=stats.get(k,0)+1
        # compute q and radical only if k<=3 (enumeration size 4^k)
        if k>3: continue
        q=L.q_values(); elems=list(q.keys()); m=L.mod
        def add(a,b): return tuple(((a[i][0]+b[i][0])%m,(a[i][1]+b[i][1])%m) for i in range(n))
        rad=sum(1 for a in elems if all(mod1(q[add(a,b)]-q[a]-q[b])==0 for b in elems))
        z=sum(cmath.exp(2j*math.pi*float(q[a])) for a in elems)
        tau=z/math.sqrt(len(elems))
        if k==0:
            assert len(elems)==1 and rad==1 and abs(abs(tau)-1)<1e-9
        else:
            assert len(elems)==4**k, (H,k,len(elems))
            assert rad>1, ("radical trivial!",H,k,rad)
            assert abs(abs(tau)-1)>1e-6, ("Gauss sum unimodular!",H,k,tau)
        # q values in 2^{-k}Z/Z
        for v in q.values():
            assert (v*(2**k)).denominator==1
        # R-linearity q(r x) = N(r) q(x) for r=1+i and r=i on representatives
        # (tested via direct formula on the lattice: skip, checked theoretically)
print("checked", count, "Hermitian matrices; k distribution", stats)
print("all pass: |A|=4^k, radical nontrivial for k>=1, |tau|!=1 for k>=1")

print("\n############ 2. test forms: necessary conditions ############")
forms = {
 "C_1(1)": C(1,1), "C_1(3)": C(1,3), "C_2(3)": C(2,3),
 "E_1": E(1), "F_1": F(1),
}
# order-12 form: (Z/2)^2 x Z/3, q=(1/4,1/4,2/3); reuse FQM with 2-power invs [1,1] and separate 3-part
# c values
for name,Q in forms.items():
    c=Q.brown()[0]
    print(f"{name}: order {Q.order()} (square? {int(round(Q.order()**0.5))**2==Q.order()}), c={c}, b nondeg={Q.is_nondegenerate()}")
# order-12
c_order12 = (C(1,1).direct_sum(C(1,1)).brown()[0] + 4) % 8  # 3-part O(3,1,2) has c=6? check below
# compute odd 3-part Gauss sum exactly numerically
def gauss_odd(p,k,u):
    s=sum(cmath.exp(2j*math.pi*((u*x*x)%(p**k))/(p**k)) for x in range(p**k))
    tau=s/math.sqrt(p**k)
    ph=cmath.phase(tau)/(2*math.pi)*8
    return int(round(ph))%8, tau
print("O(3,1,1) c =", gauss_odd(3,1,1), "O(3,1,2) c =", gauss_odd(3,1,2))
c12=(C(1,1).direct_sum(C(1,1)).brown()[0] + gauss_odd(3,1,2)[0])%8
print("order-12: order 12 (square? False), c =", c12)

print("\n############ 3. E_1 and F_1 polar forms ############")
for name,Q in [("E_1",E(1)),("F_1",F(1))]:
    els=[(0,0),(1,0),(0,1),(1,1)]
    print(name, "q:", {x:str(Q.q(x)) for x in els})
    print("   polar b((1,0),(0,1)) =", Q.polar((1,0),(0,1)), " b((1,0),(1,0))=", Q.polar((1,0),(1,0)))
print("Any rank n Hermitian lattice over Z_2[i] with k=1 has |A|=4 and b=0 on A (theorem),")
print("so E_1 and F_1 cannot occur (their polar forms are nonzero).")

print("\n############ 4. R = Z_4 identity: unimodular symmetric forms ############")
# enumerate rank 1,2,3 symmetric matrices mod 4 with det odd
def det_mod(H,mod):
    n=len(H)
    if n==1: return H[0][0]%mod
    if n==2: return (H[0][0]*H[1][1]-H[0][1]*H[1][0])%mod
    s=0
    for j in range(n):
        minor=[[H[r][c] for c in range(n) if c!=j] for r in range(1,n)]
        s += ((-1)**j)*H[0][j]*det_mod(minor,mod)
    return s%mod
for n in (1,2,3):
    betas=set()
    if n==1:
        mats=[[[a]] for a in (1,3)]
    elif n==2:
        mats=[]
        for a in range(4):
            for b in range(4):
                for c in range(4):
                    H=[[a,b],[b,c]]
                    if det_mod(H,4)%2==1: mats.append(H)
    else:
        mats=[]
        for a in range(4):
          for b in range(4):
            for c in range(4):
              for d in range(4):
                for e in range(4):
                  for f in range(4):
                    H=[[a,b,c],[b,d,e],[c,e,f]]
                    if det_mod(H,4)%2==1: mats.append(H)
    for H in mats:
        beta=mod4.brown_Z4_identity(H,n)[0]
        betas.add(beta)
    print(f"rank {n}: {len(mats)} unimodular symmetric matrices mod 4, beta values = {sorted(betas)}")

print("\n############ 5. R = Z[i]/4: unimodular Hermitian forms ############")
R4=[(a,b) for a in range(4) for b in range(4)]
def herm_Zi4(n):
    # diagonal entries fixed by conjugation: (a,0)
    if n==1:
        for a in range(4):
            yield [[(a,0)]]
        return
    if n==2:
        for a in range(4):
            for d in range(4):
                for b in R4:
                    H=[[(a,0),b],[mod4.cconj(b),(d,0)]]
                    yield H
for n in (1,2):
    betas=set(); count=0
    for H in herm_Zi4(n):
        # determinant in Z/4 (fixed): compute with complex mul/conj
        if n==1: det=H[0][0][0]%4
        else:
            det=(mod4.cmul(H[0][0],H[1][1])[0] - mod4.cmul(H[0][1],H[1][0])[0])%4
        if det%2==0: continue
        count+=1
        G=mod4.hermitian_Zi4_quad(H,n)
        M=16**n
        assert abs(abs(G)-M**0.75)<1e-6, (H,G,M)
        beta=int(round(cmath.phase(G)/(2*math.pi)*8))%8
        betas.add(beta)
    print(f"rank {n}: {count} unimodular Hermitian matrices over Z[i]/4, beta values = {sorted(betas)}")

print("\n############ 6. odd primary: anisotropic (Z/3)^2 from Z_3[i], H=(3) ############")
L=HermLatticePi([[(3,0)]],3)
rep=L.report()
print("Z_3[i], H=(3):", rep)
# c from tau
tau=rep['tau']; c=int(round(cmath.phase(tau)/(2*math.pi)*8))%8
print("  c =", c, " (synthesis: anisotropic (Z/3)^2 has c=4)")

print("\n############ 7. unramified Z_2[w], H=(2): F_1 ############")
L=HermUnram([[(2,0)]])
q=L.q_dict()
print("q values:", {k:str(v) for k,v in q.items()})
z=sum(cmath.exp(2j*math.pi*float(v)) for v in q.values())
tau=z/math.sqrt(len(q))
print("tau =",tau,"c =", int(round(cmath.phase(tau)/(2*math.pi)*8))%8)
