from fractions import Fraction
import sympy as sp, itertools
J=sp.Matrix([[2,0,0,1],[0,-2,1,0],[0,-5,2,0],[-5,0,0,-2]])
B=sp.Matrix([[0,1,0,0],[1,0,0,0],[0,0,0,-1],[0,0,-1,0]])
G=sp.Matrix([[0,5,0,0],[5,0,0,0],[0,0,0,1],[0,0,1,0]])
def mat(a,b,c,d):
    return sp.Matrix([
      [Fraction(-4*a,5)+d, c, Fraction(-b-4*c,5), Fraction(-a,5)],
      [c, Fraction(-4*a,5)+d, Fraction(a,5), Fraction(b+4*c,5)],
      [-b, -a, d, c],
      [a, b, c, d]])
sol=[]
for a,b,c,d in itertools.product(range(-10,11), repeat=4):
    M=mat(a,b,c,d)
    if any(x.q!=1 for x in M): continue
    Mz=sp.Matrix(M.tolist()) # floats? Fraction converted rational
    if Mz.det() not in (1,-1): continue
    if Mz.T*G*Mz != G: continue
    if Mz*Mz != sp.eye(4): continue
    # top-left mod5 identity
    if Mz[0,0]%5==1 and Mz[0,1]%5==0 and Mz[1,0]%5==0 and Mz[1,1]%5==1:
        sol.append((a,b,c,d,Mz))
print('found',len(sol))
for t in sol:
    a,b,c,d,M=t
    print((a,b,c,d),M.tolist(),'tr(MJ)=',sp.trace(M*J),'tr(MB)=',sp.trace(M*B))
