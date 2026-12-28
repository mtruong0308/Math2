from fractions import Fraction
from collections import Counter
import math, cmath
from fqm import C,E,F,gauss_beta,dist
from hermlib import discriminant_form

def show(name, q, extra=""):
    print(f"{name:28s} |A|={len(q):3d}  beta={gauss_beta(q)}  {extra}")
    print("   dist:", sorted((str(k),v) for k,v in Counter(q).items()))

print("=== Abstract finite quadratic modules ===")
show("C_1(1)", C(1,1))
show("C_1(3)", C(1,3))
show("C_2(3)", C(2,3))
show("E_1", E(1))
show("F_1", F(1))
show("C_1(1)^2", [ (a+b)-math.floor(a+b) for a in C(1,1) for b in C(1,1)])
show("C_1(3)^2", [ (a+b)-math.floor(a+b) for a in C(1,3) for b in C(1,3)])
show("C_1(1)+C_1(3)", [ (a+b)-math.floor(a+b) for a in C(1,1) for b in C(1,3)])
show("C_2(1)^2", [ (a+b)-math.floor(a+b) for a in C(2,1) for b in C(2,1)])
show("C_2(1)+C_2(3)", [ (a+b)-math.floor(a+b) for a in C(2,1) for b in C(2,3)])
show("E_2", E(2))
show("F_2", F(2))

print("\n=== Explicit Hermitian lattices over Z_2[i] ===")
def hermitian(name, A, B):
    res = discriminant_form(A,B)
    print(f"{name:28s} rank_R={res['n']} |A|={res['order']:3d} exps={sorted(res['exps'])} beta={res['beta']}")
    print("   q_counts:", sorted((f"{r}/{1<<k}" if k>0 else "0", c) for (r,k),c in res['q_counts'].items()))

# blocks
hermitian("<1>", [[1]], [[0]])
hermitian("<3>", [[3]], [[0]])
hermitian("<2>", [[2]], [[0]])
hermitian("<6>", [[6]], [[0]])
hermitian("H(0)=[[0,1],[1,0]]", [[0,1],[1,0]], [[0,0],[0,0]])
hermitian("A(0,0)=[[1,1],[1,-2]]", [[1,1],[1,-2]], [[0,0],[0,0]])
hermitian("H(1)=[[0,1+i],[1-i,0]]", [[0,1],[1,0]], [[0,1],[-1,0]])
hermitian("A(1,1)=[[2,1+i],[1-i,-2]]", [[2,1],[1,-2]], [[0,1],[-1,0]])
hermitian("<1> + <3>", [[1,0],[0,3]], [[0,0],[0,0]])
hermitian("<1> + <1>", [[1,0],[0,1]], [[0,0],[0,0]])

print("\n=== Anisotropic (Z/3)^2 over Z_3[i] ===")
# F_9 = F_3[i]; q(a+bi) = (a^2+b^2)/3 mod 1
vals=[]
for a in range(3):
    for b in range(3):
        vals.append(Fraction((a*a+b*b)%3, 3))
show("(Z/3)^2 aniso", vals, "(q(a+bi)=(a^2+b^2)/3)")

print("\n=== order-12 class ===")
q2=[(a+b)-math.floor(a+b) for a in C(1,1) for b in C(1,1)]  # C_1(1)^2 beta 2
q3=[Fraction((2*z*z) % 3, 3) for z in range(3)]  # (Z/3, 2z^2/3) = O(3,1,2), beta 6
q12=[(a+b)-math.floor(a+b) for a in q2 for b in q3]
show("(Z/2)^2 x Z/3, (1/4,1/4,2/3)", q12)
print("c(2-part)=", gauss_beta(q2), " c(3-part)=", gauss_beta(q3), " sum=", (gauss_beta(q2)+gauss_beta(q3))%8)
