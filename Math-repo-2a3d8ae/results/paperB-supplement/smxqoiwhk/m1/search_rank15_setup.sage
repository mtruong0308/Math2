from sage.all import *
from sage.modules.free_quadratic_module_integer_symmetric import IntegralLattice
from collections import Counter

def cartan_A(n):
    M = matrix(ZZ, n, n, 0)
    for i in range(n):
        M[i,i] = 2
        if i+1 < n:
            M[i,i+1] = M[i+1,i] = -1
    return M

def cartan_D(n):
    M = matrix(ZZ, n, n, 0)
    for i in range(n): M[i,i] = 2
    for i in range(n-3): M[i,i+1] = M[i+1,i] = -1
    M[n-3,n-2] = M[n-2,n-3] = -1
    M[n-3,n-1] = M[n-1,n-3] = -1
    return M

def cartan_E6():
    # Bourbaki: edges 1-3,3-4,4-5,5-6,2-4
    M = matrix(ZZ,6,6,0)
    for i in range(6): M[i,i]=2
    edges=[(0,2),(2,3),(3,4),(4,5),(1,3)]
    for i,j in edges:
        M[i,j]=M[j,i]=-1
    return M

def cartan_E7():
    return matrix(ZZ,[[2,-1,0,0,0,0,0],[-1,2,-1,0,0,0,0],[0,-1,2,-1,0,0,-1],[0,0,-1,2,-1,0,0],[0,0,0,-1,2,-1,0],[0,0,0,0,-1,2,0],[0,0,-1,0,0,0,2]])

def cartan_E8():
    return matrix(ZZ,[[2,-1,0,0,0,0,0,0],[-1,2,-1,0,0,0,0,0],[0,-1,2,-1,0,0,0,-1],[0,0,-1,2,-1,0,0,0],[0,0,0,-1,2,-1,0,0],[0,0,0,0,-1,2,-1,0],[0,0,0,0,0,-1,2,0],[0,0,-1,0,0,0,0,2]])

def cartan(name):
    if name[0]=='A': return cartan_A(int(name[1:]))
    if name[0]=='D': return cartan_D(int(name[1:]))
    if name=='E6': return cartan_E6()
    if name=='E7': return cartan_E7()
    if name=='E8': return cartan_E8()
    raise ValueError(name)

def gram_of(comps):
    return block_diagonal_matrix([cartan(c) for c in comps])

def qdist(D):
    # returns dict q value (as Fraction) -> count, for all elements
    c=Counter()
    for x in D:
        v=x.q()
        # x.q() in Q/2Z; convert to Fraction
        try:
            f=v.lift()
        except Exception:
            f=v
        c[f]+=1
    return c

def is_delta3_2(D):
    inv=tuple(D.invariants())
    if inv!=(2,2,2): return False
    c=qdist(D)
    # Sage q in Q/2Z = 2*(Q/Z): expected 0^3, 1/2, 1, 3/2^3
    expected=Counter([QQ(0)]*3+[QQ(1)/2,QQ(1),QQ(3)/2]*1)
    # fix construction
    expected=Counter({QQ(0):3, QQ(1)/2:1, QQ(1):1, QQ(3)/2:3})
    return c==expected

def is_delta3_1(D):
    if tuple(D.invariants())!=(2,2,2): return False
    c=qdist(D)
    expected=Counter({QQ(0):3, QQ(1)/2:3, QQ(1):1, QQ(3)/2:1})
    return c==expected

# test
R = IntegralLattice(block_diagonal_matrix([cartan_A(1), cartan_D(6)]))
D=R.discriminant_group()
print('A1+D6 invariants', D.invariants(), qdist(D), 'delta3_2?', is_delta3_2(D))
R9 = IntegralLattice(block_diagonal_matrix([cartan_A(1),cartan_A(1),cartan_E7()]))
print('A1^2+E7', qdist(R9.discriminant_group()), is_delta3_1(R9.discriminant_group()))
RD8A1 = IntegralLattice(block_diagonal_matrix([cartan_D(8),cartan_A(1)]))
print('D8+A1', qdist(RD8A1.discriminant_group()), is_delta3_1(RD8A1.discriminant_group()))
