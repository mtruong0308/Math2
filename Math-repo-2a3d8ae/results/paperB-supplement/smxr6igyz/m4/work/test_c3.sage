from sage.all import *
from itertools import product
C9=CyclotomicField(9); z=C9.gen()
F3=GF(3)
print('sym forms over F3:')
forms={}
for a,b,c in product(range(3), repeat=3):
    A=matrix(F3,[[a,b],[b,c]])
    if A.det()==0: continue
    qvals=[]
    for x1 in range(3):
        for x2 in range(3):
            v=vector(F3,[x1,x2]); num=int(v*A*v)
            qvals.append(QQ(num)/3)
    key=tuple(sorted(set(qvals)))
    forms.setdefault(key,[]).append((a,b,c))
print({str(k):len(v) for k,v in forms.items()})
for name,A in [('H',matrix(F3,[[0,2],[2,0]])),('An',matrix(F3,[[1,0],[0,1]]))]:
    qvals=[]
    for x1 in range(3):
        for x2 in range(3):
            v=vector(F3,[x1,x2]); num=int(v*A*v); qvals.append(QQ(num)/3)
    G=sum(z**(3*int(q*3)) for q in qvals)
    print(name,'qvals',qvals,'G',G,'G^2',G*G)
    # Aut
    aut=0
    for a,b,c,d in product(range(3), repeat=4):
        M=matrix(F3,[[a,b],[c,d]])
        if M.det()==0: continue
        ok=True
        for x1 in range(3):
            for x2 in range(3):
                v=vector(F3,[x1,x2]); w=M*v
                if w*A*w != v*A*v: ok=False; break
            if not ok: break
        if ok: aut+=1
    print(' aut',aut)
