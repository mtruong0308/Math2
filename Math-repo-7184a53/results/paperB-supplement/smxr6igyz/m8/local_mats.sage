from sage.all import *
def red(x): return x-floor(x)
def add_mod1(a,b): return tuple(red(x+y) for x,y in zip(a,b))
def qval(y,C):
    s=QQ(0); n=len(y)
    for i in range(n):
        if y[i]:
            t=QQ(0)
            for j in range(n):
                if y[j]: t+=C[i,j]*y[j]
            s+=y[i]*t
    return red(s/2)
def enum_module(C):
    n=C.nrows(); Cinv=C.change_ring(QQ).inverse()
    zero=tuple(QQ(0) for _ in range(n))
    gens=[tuple(red(QQ(Cinv[i,j])) for i in range(n)) for j in range(n)]
    elems={zero}; fr=[zero]
    while fr:
        nw=[]
        for x in fr:
            for g in gens:
                y=add_mod1(x,g)
                if y not in elems: elems.add(y); nw.append(y)
        fr=nw
    assert len(elems)==int(C.det())
    keys=[zero]+sorted(k for k in elems if k!=zero)
    return keys,{k:i for i,k in enumerate(keys)}
def dual_perm(P,C,keys,keyidx):
    Cinv=C.change_ring(QQ).inverse()
    A=Cinv*P.transpose().inverse()*C
    res=[]
    for k in keys:
        yv=vector(QQ,k)
        yp=A*yv
        kp=tuple(red(QQ(x)) for x in yp)
        assert kp in keyidx, (k,kp)
        res.append(keyidx[kp])
    return tuple(res)
def cartan_A(n):
    M=matrix(ZZ,n,n,0)
    for i in range(n):
        M[i,i]=2
        if i+1<n: M[i,i+1]=M[i+1,i]=-1
    return M
def cartan_D(n):
    M=matrix(ZZ,n,n,0)
    for i in range(n): M[i,i]=2
    for i in range(n-3): M[i,i+1]=M[i+1,i]=-1
    M[n-3,n-2]=M[n-2,n-3]=-1
    M[n-3,n-1]=M[n-1,n-3]=-1
    return M
def cartan_E6():
    return matrix(ZZ, [[2,-1,0,0,0,0],[-1,2,-1,0,0,0],[0,-1,2,-1,0,-1],[0,0,-1,2,-1,0],[0,0,0,-1,2,0],[0,0,-1,0,0,2]])

# A9 negation
C=cartan_A(9); keys,idx=enum_module(C)
P9=matrix(ZZ,9,9,0)
for i in range(9): P9[8-i,i]=1
print('A9 P^T C P',P9.transpose()*C*P9==C,'P2',P9*P9==identity_matrix(ZZ,9))
dp=dual_perm(P9,C,keys,idx)
neg=[idx[tuple(red(-x) for x in k)] for k in keys]
print('A9 induced neg?',dp==tuple(neg))

# D6
C=cartan_D(6); keys,idx=enum_module(C)
n=6
B=matrix(ZZ,n,n,0)
for i in range(n-1):
    B[i,i]=1; B[i+1,i]=-1
B[n-2,n-1]=1; B[n-1,n-1]=1
print('B gram D6?',B.transpose()*B==C)
S=diagonal_matrix(ZZ,[-1]+[1]*(n-1))
P=B.inverse()*S*B
print('D6 P integer',P.change_ring(ZZ)==P,'PTC P',P.transpose()*C*P==C)
print(P)
dp=dual_perm(P,C,keys,idx)
# spinor classes from columns 0,n-2,n-1 of Cinv
Cinv=C.change_ring(QQ).inverse()
cls=[tuple(red(Cinv[i,j]) for i in range(n)) for j in [0,n-2,n-1]]
print('D6 classes',[idx[x] for x in cls])
print('D6 dual perm',dp)

# E6
C=cartan_E6(); keys,idx=enum_module(C)
print('E6 module size',len(keys))
L=IntegralLattice(C); G=L.automorphisms(); Im=identity_matrix(ZZ,6)
# desired negation perm
neg=[idx[tuple(red(-x) for x in k)] for k in keys]
found=None
for Pe in G:
    P=matrix(ZZ,Pe).transpose()
    if P*P==Im and P.transpose()*C*P==C:
        dp=dual_perm(P,C,keys,idx)
        if dp==tuple(neg):
            found=P; break
print('E6 found outer matrix', found is not None)
if found: print(found)

# D4
C=matrix(ZZ,[[2,-1,0,0],[-1,2,-1,-1],[0,-1,2,0],[0,-1,0,2]])
keys,idx=enum_module(C)
Cinv=C.change_ring(QQ).inverse()
# leaves are nodes 0,2,3
leaf=[0,2,3]
cls=[tuple(red(Cinv[i,j]) for i in range(4)) for j in leaf]
print('D4 nonzero idx', [idx[x] for x in cls], 'keys', keys)
# desired swaps of classes 0,1 and 0,2
def desired(a,b):
    ca,cb=cls[a],cls[b]; cc=cls[3-a-b] if False else [c for c in cls if c not in (ca,cb)][0]
    zero=tuple(QQ(0) for _ in range(4))
    d={zero:zero, ca:cb, cb:ca, cc:cc}
    return tuple(idx[d[k]] for k in keys)
L=IntegralLattice(C); G=L.automorphisms(); Im=identity_matrix(ZZ,4)
found=[]
for Pe in G:
    P=matrix(ZZ,Pe).transpose()
    if P*P==Im and P.transpose()*C*P==C:
        dp=dual_perm(P,C,keys,idx)
        for a,b in [(0,1),(0,2),(1,2)]:
            if dp==desired(a,b) and (a,b) not in [(x[0],x[1]) for x in found]:
                found.append(((a,b),P))
        if len(found)>=3: break
print('D4 found swaps', [(ab) for ab,P in found])
for ab,P in found: print(ab,P)
