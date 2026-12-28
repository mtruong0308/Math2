from sage.all import *
from sage.modules.free_quadratic_module_integer_symmetric import IntegralLattice
from collections import Counter
from fractions import Fraction as F
# use Sage QQ for modular arithmetic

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
    M = matrix(ZZ,6,6,0)
    for i in range(6): M[i,i]=2
    for i,j in [(0,2),(2,3),(3,4),(4,5),(1,3)]:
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

def frac_mod1(x):
    x=QQ(x)
    return x - floor(x)

def vec_mod1(v):
    return tuple(frac_mod1(x) for x in v)

def add_key(a,b):
    return tuple(frac_mod1(x+y) for x,y in zip(a,b))

def neg_key(a):
    return tuple(frac_mod1(-x) for x in a)

def matvec_row(key, M):
    # key row vector standard coordinates over Q, M integer square; return mod1 key
    n=len(key)
    out=[]
    for j in range(n):
        s=QQ(0)
        for i in range(n):
            if key[i]: s += key[i]*int(M[i,j])
        out.append(frac_mod1(s))
    return tuple(out)

def inner_G(a,G,b):
    # a G b^T as Fraction
    n=len(a)
    # compute G*b
    gb=[sum(G[i][j]*b[j] for j in range(n) if b[j]!=0) for i in range(n)]
    return sum(a[i]*gb[i] for i in range(n) if a[i]!=0)

def disc_keys(R):
    D=R.discriminant_group()
    keys=[]
    for x in D:
        v=x.lift()
        keys.append(vec_mod1(v))
    # unique
    assert len(set(keys))==len(keys)
    return D, keys

def qval_key(key,G):
    # returns Fraction q in Q/Z (x^2/2 mod1)
    x=inner_G(key,G,key)
    return frac_mod1(x/2)

def qdist_keys(keys,G):
    return Counter(qval_key(k,G) for k in keys)

def is_delta(qd):
    # qd Counter fractions mod1; Delta3^2 original values 0^3,1/4,1/2,3/4^3
    d32=Counter({QQ(0):3,QQ(1)/4:1,QQ(1)/2:1,QQ(3)/4:3})
    d31=Counter({QQ(0):3,QQ(1)/4:3,QQ(1)/2:1,QQ(3)/4:1})
    if qd==d32: return 2
    if qd==d31: return 1
    return 0

def isometry_check(G,P):
    return P*G*P.transpose()==G

def diag_inv_D(n):
    P = identity_matrix(ZZ,n)
    P[n-2,n-2]=0; P[n-1,n-1]=0; P[n-2,n-1]=1; P[n-1,n-2]=1
    return P

def diag_inv_A(n):
    P=identity_matrix(ZZ,n)
    for i in range(n//2):
        P[i,i]=0; P[n-1-i,n-1-i]=0; P[i,n-1-i]=1; P[n-1-i,i]=1
    # careful n even with middle? A_n has n simple roots, diagram reversal permutation i<->n-1-i
    return P

def diag_inv_E6():
    P=identity_matrix(ZZ,6)
    # E6 nodes 0..5 edges 0-2,2-3,3-4,4-5,1-3; involution 0<->5,2<->4
    perm={0:5,5:0,2:4,4:2,1:1,3:3}
    P=matrix(ZZ,6,6,0)
    for i,j in perm.items(): P[j,i]=1  # column? permutation matrix rows/cols; P maps basis? check preserve G
    return P

def embed_block(ncols, r, P):
    M = identity_matrix(ZZ,ncols)
    for i in range(P.nrows()):
        for j in range(P.ncols()):
            M[r+i,r+j]=P[i,j]
    return M

def block_swap(ncols, r1, r2, k):
    M=identity_matrix(ZZ,ncols)
    for t in range(k):
        # swap basis vectors r1+t and r2+t
        M[r1+t,r1+t]=0; M[r2+t,r2+t]=0; M[r1+t,r2+t]=1; M[r2+t,r1+t]=1
    return M
