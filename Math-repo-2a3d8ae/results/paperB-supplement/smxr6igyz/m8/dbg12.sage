from sage.all import *
def cartan_A(n):
    M=matrix(ZZ,n,n,0)
    for i in range(n):
        M[i,i]=2
        if i+1<n: M[i,i+1]=M[i+1,i]=-1
    return M
def red(x): return x-floor(x)
def add_mod1(a,b): return tuple(red(x+y) for x,y in zip(a,b))
C9=cartan_A(9); C=block_diagonal_matrix(C9,C9)
C9inv=C9.change_ring(QQ).inverse()
lam1=vector(QQ,[C9inv[i,0] for i in range(9)]+[0]*9)
lam1p=vector(QQ,[0]*9+[C9inv[i,0] for i in range(9)])
h=2*lam1+4*lam1p
hkey=tuple(red(QQ(x)) for x in h)
P9=matrix(ZZ,9,9,0)
for i in range(9): P9[8-i,i]=-1
Peps1=block_diagonal_matrix(P9,identity_matrix(ZZ,9))
Peps2=block_diagonal_matrix(identity_matrix(ZZ,9),P9)
Ptau=block_matrix(ZZ,[[0*identity_matrix(ZZ,9),identity_matrix(ZZ,9)],[identity_matrix(ZZ,9),0*identity_matrix(ZZ,9)]])
Cinv=C.change_ring(QQ).inverse()
def dual_img(P,y):
    yv=vector(QQ,[QQ(x) for x in y])
    yp=Cinv * P.transpose().inverse() * C * yv
    return tuple(red(QQ(x)) for x in yp)
for name,P in [('eps1',Peps1),('eps2',Peps2),('tau',Ptau),('tau*eps1',Ptau*Peps1),('tau*eps2',Ptau*Peps2),('eps1*tau',Peps1*Ptau),('eps2*tau',Peps2*Ptau),('eps1*eps2',Peps1*Peps2)]:
    y=dual_img(P,hkey)
    # check if y in H multiples of hkey
    Hset={tuple(QQ(0) for _ in range(18))}
    for k in range(1,5):
        cur=Hset.copy()
    cur=tuple(QQ(0) for _ in range(18))
    ok=False
    for k in range(5):
        if cur==y: ok=True
        cur=add_mod1(cur,hkey)
    print(name, 'stabilizes H:', ok, 'image', y[:3], '...')
