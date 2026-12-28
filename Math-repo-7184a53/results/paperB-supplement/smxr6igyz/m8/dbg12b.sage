from sage.all import *
def cartan_A(n):
    M=matrix(ZZ,n,n,0)
    for i in range(n):
        M[i,i]=2
        if i+1<n: M[i,i+1]=M[i+1,i]=-1
    return M
def red(x): return x-floor(x)
def add_mod1(a,b): return tuple(red(x+y) for x,y in zip(a,b))
def neg_mod1(a): return tuple(red(-x) for x in a)
C9=cartan_A(9); C=block_diagonal_matrix(C9,C9)
C9inv=C9.change_ring(QQ).inverse()
lam1=vector(QQ,[C9inv[i,0] for i in range(9)]+[0]*9)
lam1p=vector(QQ,[0]*9+[C9inv[i,0] for i in range(9)])
h=2*lam1+4*lam1p
hkey=tuple(red(QQ(x)) for x in h)
print('hkey first block', hkey[:9])
print('hkey second block', hkey[9:])
# multiples
cur=tuple(QQ(0) for _ in range(18))
H=[]
for k in range(5):
    H.append(cur); cur=add_mod1(cur,hkey)
print('H size', len(set(H)))
for idx,k in enumerate(H): print(' H',idx, tuple(str(x) for x in k[:3]),'...')
# negation of first block
def negblock(k,b):
    out=list(k); a=0 if b==0 else 9
    for i in range(a,a+9): out[i]=red(-out[i])
    return tuple(out)
for name,f in [('eps1',lambda k:negblock(k,0)),('eps2',lambda k:negblock(k,1)),('swap',lambda k:tuple(list(k[9:])+list(k[:9]))),('tau_eps1',lambda k: tuple(list(negblock(k,0)[9:])+list(negblock(k,0)[:9])) )]:
    imgs=[f(k) for k in H]
    inset=all(x in H for x in imgs)
    print(name,'stabilizes H?',inset)
    if not inset:
        print('  image of h in H?', imgs[1] in H)
