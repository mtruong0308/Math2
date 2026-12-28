#!/usr/bin/env python3
"""Exact certificates for the Kneser--Eichler structure theorem (direction d3).

Lattice convention: Gram matrix G is symmetric integer, (x,y)=x^T G y.
A column matrix M is a lattice isometry iff M^T G M = G.
It acts trivially on A_L=L^*/L iff (M-I)G^{-1} has integer entries
(columns of G^{-1} are a Z-basis of L^*).
"""
from fractions import Fraction
import sympy as sp

I = sp.eye

def U(p=1):
    return sp.Matrix([[0,p],[p,0]])

def block_diag(*ms):
    n=sum(m.rows for m in ms)
    G=sp.zeros(n,n); i=0
    for m in ms:
        G[i:i+m.rows, i:i+m.cols] = m
        i += m.rows
    return G

def is_isometry(M,G):
    return sp.simplify(M.T*G*M-G)==sp.zeros(G.rows,G.cols)

def trivial_on_disc(M,G):
    """Check (M-I)G^{-1} integral."""
    A = (M-sp.eye(G.rows))*G.inv()
    for x in A:
        if x.q != 1:
            return False
    return True

def reflection(G,v):
    """sigma_v(x)=x-2(v,x)/(v,v)v, v a column vector."""
    v=sp.Matrix(v)
    q=(v.T*G*v)[0]
    assert q != 0
    coeff=sp.Rational(2,1)/q
    M=sp.eye(G.rows) - coeff * (v*v.T*G)
    return M

def eichler(G,e,a):
    """t(e,a)(x)=x-(a,x)e+(e,x)a-(a,a)(e,x)e/2
    columns e,a."""
    e=sp.Matrix(e); a=sp.Matrix(a)
    ee=(e.T*G*e)[0]; aa=(a.T*G*a)[0]; ea=(e.T*G*a)[0]
    assert ee==0 and ea==0 and aa%2==0
    T = sp.eye(G.rows) - e*(a.T*G) + a*(e.T*G) - sp.Rational(aa,2)*e*(e.T*G)
    return T

def det(M):
    return M.det()

def sn_real_reflection(v2):
    # sn_R(sigma_v) = -v^2/2 in R*/squares -> sign
    z=sp.Rational(-v2,2)
    return '+' if z>0 else ('-' if z<0 else '0')

def report(name,G):
    n=G.rows
    print(f"=== {name}: rank {n} ===")
    print("Gram =", G.tolist())
    print("det =", det(G), " signature =", G.eigenvals())
    for p in (2,3,5):
        print(f"rank of G mod {p} = {G.applyfunc(lambda z: z%p).rank()}")
    return n

# Main application lattice: L = U + U + 5U, rank 6, discriminant H_5.
G = block_diag(U(1), U(1), U(5))
report("L = U^2 + 5U (rank 6)", G)
print("det G =", G.det(), "(odd, not divisible by 3): rank_2(L)=rank_3(L)=6")

# Roots of opposite sign in the first U plane: e-f (square -2), e+f (+2).
basis=[sp.eye(6).col(i) for i in range(6)]
e1,f1,e2,f2,e3,f3=basis
vminus=e1-f1; vplus=e1+f1
Sm=reflection(G,vminus); Sp=reflection(G,vplus)
print("v_-^2 =", (vminus.T*G*vminus)[0], " v_+^2 =", (vplus.T*G*vplus)[0])
for nm,M,v in [('sigma_(e1-f1)',Sm,vminus),('sigma_(e1+f1)',Sp,vplus)]:
    print(nm, "isometry:",is_isometry(M,G),
          "trivial on A_L:",trivial_on_disc(M,G),
          "det:",det(M), "square=I:",M*M==I(6), "(v^2)-invariant:",(v.T*G*v)[0])
# (det, sn_R) pairs: encode 1 or -1
print("(det,sn_R) for sigma_-:",(int(det(Sm)), sn_real_reflection((vminus.T*G*vminus)[0])))
print("(det,sn_R) for sigma_+:",(int(det(Sp)), sn_real_reflection((vplus.T*G*vplus)[0])))
print("sigma_- sigma_+ = sigma_+ sigma_-:",Sm*Sp==Sp*Sm," product square=I:",(Sm*Sp)**2==I(6))
# They generate a V4 in N since intersection with P is trivial by det/sn.

# Eichler transvections. e=e1, f=f1 are dual isotropic. Take a in the orthogonal complement of U1.
# a = f2 (isotropic), a = e2, a = e3+f3 (norm 10).
for label,a in [('f2',f2),('e2',e2),('e3+f3',e3+f3),('2e3+f3',2*e3+f3)]:
    T=eichler(G,e1,a)
    print(f"t(e1,{label}): integral={all(x.q==1 for x in T)}, isometry={is_isometry(T,G)}, "
          f"disc-trivial={trivial_on_disc(T,G)}, det={det(T)}, T(e1)=e1={T*e1==e1}, "
          f"unipotent(N^3=0)={(T-I(6))**3==sp.zeros(6,6)}")

# A second hyperbolic plane in L is spanned by e2,f2.
# Check e1,f1,e2,f2 Gram block U^2.
B=sp.Matrix.hstack(e1,f1,e2,f2)
print("Gram on first two hyperbolic planes =", (B.T*G*B).tolist())

# Check discriminant form computationally: dual generators e3/5, f3/5 have q.
for vec,name in [(e3/5,'e3/5'),(f3/5,'f3/5')]:
    q=(vec.T*G*vec)[0]/2
    print(name,"q =",sp.Rational(q), "mod 1 =", sp.Rational(q)-int(sp.floor(q)))
b=(e3/5).T*G*(f3/5)
print("b(e3/5,f3/5)=",b[0,0], "; q(a e3/5+b f3/5)=ab/5")

# Compare 3U case: L' = U^2 + 3U.
G3=block_diag(U(1),U(1),U(3))
print("\n=== Comparison L' = U^2 + 3U (rank 6) ===")
print("det =",G3.det()," rank mod 2 =",G3.applyfunc(lambda z:z%2).rank(),
      " rank mod 3 =",G3.applyfunc(lambda z:z%3).rank())
print("Thus rank_3(L')=4<5: Kneser rank condition fails exactly at p=3.")

# General rank criterion for L=U^2+L0:
# rank_2(L)=rank(G mod 2), rank_3(L)=rank(G mod3) for nonsingular Gram matrices over F_p.
# (When det may be 0 mod p, rank of reduction equals max rank sublattice with det prime to p.)


# Further Kneser-range applications.
# L = U^2 + A_2 + A_1, rank 7, discriminant Z/3 + Z/2.
A2=sp.Matrix([[2,-1],[-1,2]])
A1=sp.Matrix([[2]])
G7=block_diag(U(1),U(1),A2,A1)
print("\n=== L = U^2 + A_2 + A_1 (rank 7) ===")
print("det =",G7.det())
print("rank mod 2 =",G7.applyfunc(lambda z:z%2).rank(),
      " rank mod 3 =",G7.applyfunc(lambda z:z%3).rank())

# L = U^3 + 3U, rank 8, meets rank_2>=6 and rank_3>=5.
G8=block_diag(U(1),U(1),U(1),U(3))
print("\n=== L = U^3 + 3U (rank 8) ===")
print("det =",G8.det())
print("rank mod 2 =",G8.applyfunc(lambda z:z%2).rank(),
      " rank mod 3 =",G8.applyfunc(lambda z:z%3).rank())

# L = 5U + U (rank 4 target) fails both rank bounds.
G4=block_diag(U(5),U(1))
print("\n=== L = 5U + U (rank 4) ===")
print("det =",G4.det())
print("rank mod 2 =",G4.applyfunc(lambda z:z%2).rank(),
      " rank mod 3 =",G4.applyfunc(lambda z:z%3).rank())
