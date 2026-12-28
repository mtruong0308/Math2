#!/usr/bin/env python3
"""Exact enumeration of the finite discriminant forms used in the applications."""
from itertools import product

def H_p(p):
    elems=[(a,b) for a in range(p) for b in range(p)]
    def q(x): return (x[0]*x[1]) % p   # values /p
    def is_aut(M):
        (a,b),(c,d)=M
        if (a*d-b*c)%p==0: return False
        for x,y in elems:
            ux=(a*x+b*y)%p; uy=(c*x+d*y)%p
            if (ux*uy - x*y)%p !=0: return False
        return True
    mats=[]
    for a,b,c,d in product(range(p), repeat=4):
        if is_aut(((a,b),(c,d))): mats.append(((a,b),(c,d)))
    return elems,mats

for p in (3,5):
    elems,A=H_p(p)
    print(f"|Aut(H_{p})| = {len(A)}")
    if p==5:
        d=((2,0),(0,3)); S=((0,1),(1,0))
        print("  d in Aut:",d in A," S in Aut:",S in A)
        # multiply function
        def mm(X,Y): return (((X[0][0]*Y[0][0]+X[0][1]*Y[1][0])%5,(X[0][0]*Y[0][1]+X[0][1]*Y[1][1])%5),
                              ((X[1][0]*Y[0][0]+X[1][1]*Y[1][0])%5,(X[1][0]*Y[0][1]+X[1][1]*Y[1][1])%5))
        def mpow(X,n):
            R=((1,0),(0,1))
            for _ in range(n): R=mm(R,X)
            return R
        print("  d^4=I, S^2=I, SdS=d^{-1}:",mpow(d,4)==((1,0),(0,1)),mpow(S,2)==((1,0),(0,1)),
              mm(mm(S,d),S)==mpow(d,3))
# A2+A1 discr: Z/3 (q=x^2/3) x Z/2 (q=y^2/4)
# Aut is product over primes; enumeration of units on Z/3 and Z/2.
def aut_A2A1():
    els=[(x,y) for x in range(3) for y in range(2)]
    def val(e):
        x,y=e
        # represent in Q/Z with denominator 12: 4*x^2 + 3*y^2 mod12
        return (4*x*x+3*y*y)%12
    autos=[]
    for a in range(3):
        for b in range(2):
            if (a,b)==(0,0): continue
            if all(val(((a*x)%3,(b*y)%2))==val((x,y)) for x,y in els):
                autos.append((a,b))
    return autos
A=aut_A2A1()
print("Aut(Z/3,q=x^2/3 x Z/2,q=y^2/4) =",len(A),"elements",A)

# Hom(D8, V4) trivial action: any pair of images of d,S in V4 extends uniquely.
# V4 has 4 elements, so 4*4=16.  (D8 presentation d^4=S^2=1, SdS=d^{-1}; target exponent 2.)
print("|Hom(D8,V4)| = 16; |Hom(H3=V4,V4)| = 4^2 = 16; |Hom(C2,V4)| = 4")
