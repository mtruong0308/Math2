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
keys=[]; idx={}
Cinv=C.change_ring(QQ).inverse()
zero=tuple(QQ(0) for _ in range(18))
gens=[tuple(red(QQ(Cinv[i,j])) for i in range(18)) for j in range(18)]
elems={zero}; fr=[zero]
while fr:
    nw=[]
    for x in fr:
        for g in gens:
            y=add_mod1(x,g)
            if y not in elems: elems.add(y); nw.append(y)
    fr=nw
keys=[zero]+sorted(k for k in elems if k!=zero); idx={k:i for i,k in enumerate(keys)}
def apply_eps(b):
    def f(k):
        out=list(k); a=0 if b==0 else 9
        for i in range(a,a+9): out[i]=red(-out[i])
        return tuple(out)
    return f
def apply_tau(k): return tuple(list(k[9:])+list(k[:9]))
def perm(f): return tuple(idx[f(k)] for k in keys)
eps1=perm(apply_eps(0)); eps2=perm(apply_eps(1)); tau=perm(apply_tau)
# h key
C9inv=C9.change_ring(QQ).inverse()
lam1=vector(QQ,[C9inv[i,0] for i in range(9)]+[0]*9)
lam1p=vector(QQ,[0]*9+[C9inv[i,0] for i in range(9)])
hkey=tuple(red(QQ(x)) for x in (2*lam1+4*lam1p))
H={zero}; fr=[zero]
while fr:
    nw=[]
    for x in fr:
        y=add_mod1(x,hkey)
        if y not in H: H.add(y); nw.append(y)
    fr=nw
Hidx={idx[k] for k in H}
def comp(p,q): return tuple(p[q[i]] for i in range(len(q)))
# represent D8 elements as matrices/words; use generators as permutations on keys
idp=tuple(range(len(keys)))
# BFS words
from collections import deque
words={idp: ()}
q=deque([idp])
names={0:'e1',1:'e2',2:'t'}
gens=[eps1,eps2,tau]
while q:
    x=q.popleft()
    for gi,g in enumerate(gens):
        y=comp(g,x)
        if y not in words:
            words[y]=words[x]+(gi,)
            q.append(y)
print('group size',len(words))
for p,w in words.items():
    if {p[h] for h in Hidx}==Hidx:
        order=1; cur=p
        while cur!=idp: cur=comp(cur,p); order+=1
        print('S element word (left applied first?)', [names[g] for g in w], 'order',order)
print('relations check: (tau*eps1)^2 =', comp(tau,eps1))
# Actually list explicit elements: identity, eps1*eps2, tau*eps1, tau*eps2?
for w in [(),(0,),(1,),(0,1),(2,0),(2,1),(0,2),(1,2)]:
    p=idp
    for g in w: p=comp(gens[g],p)
    stab={p[h] for h in Hidx}==Hidx
    # order
    cur=p; o=1
    while cur!=idp: cur=comp(cur,p); o+=1
    print(w, 'stab',stab, 'order',o)
