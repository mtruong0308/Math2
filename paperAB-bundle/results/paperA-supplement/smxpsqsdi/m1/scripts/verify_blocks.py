# Verify the four indecomposable Hermitian R-lattices (Jacobowitz, e=2)
# and print their trace-form discriminant invariants.
from hermlib import discriminant_form
from fqm import C,E,F,gauss_beta
from fractions import Fraction
from collections import Counter
import math, itertools

pi=(1,1); pib=(1,-1)

def mat_type1(n,u):
    return [[2**(n-1)*u]], [[0]]
def mat_type2(n):
    s=2**(n-1); return [[0,s],[s,0]], [[0,0],[0,0]]
def mat_type3(n):
    s=2**(n-1)
    return [[0,s*pi[0]],[s*pi[0],0]], [[0,s*pi[1]],[-s*pi[1],0]]
def mat_type4(n):
    s=2**(n-1)
    return [[2*s,s*pi[0]],[s*pi[0],2*s]], [[0,s*pi[1]],[-s*pi[1],0]]

def iter_blocks():
    for n in [1,2,3]:
        yield f"<2^{n-1}>", mat_type1(n,1), f"C_{n}(1)^2"
        yield f"<3*2^{n-1}>", mat_type1(n,3), f"C_{n}(3)^2"
        yield f"2^{n-1}H", mat_type2(n), f"E_{n}^2"
        yield f"2^{n-1}H_pi", mat_type3(n), f"E_{n}E_{n+1}"
        yield f"2^{n-1}A_pi", mat_type4(n), f"F_{n}F_{n+1}"

print("Hermitian block -> trace discriminant")
for name, (A,B), pred in iter_blocks():
    res=discriminant_form(A,B)
    print(f"{name:14s} |A|={res['order']:5d} exps={sorted(res['exps'])} beta={res['beta']} predicted={pred}")
