from fractions import Fraction
import sys
p=5; D=16*p
G=[[0,1,0,0,0],[1,0,0,0,0],[0,0,0,1,0],[0,0,1,0,0],[0,0,0,0,D]]
def dot(x,y): return x[0]*y[1]+x[1]*y[0]+x[2]*y[3]+x[3]*y[2]+D*x[4]*y[4]
def norm(x): return dot(x,x)
def projH(u1,u2):
    m1=norm(u1); m2=norm(u2)
    H=[[0]*5 for _ in range(5)]
    # precompute Gu1,Gu2
    Gu1=[sum(G[j][k]*u1[k] for k in range(5)) for j in range(5)]
    Gu2=[sum(G[j][k]*u2[k] for k in range(5)) for j in range(5)]
    for i in range(5):
        for j in range(5):
            val=Fraction(2*u1[i]*Gu1[j],m1)+Fraction(2*u2[i]*Gu2[j],m2)-(1 if i==j else 0)
            if val.denominator!=1: return None
            H[i][j]=int(val)
    return H
def act(H):
    for i in range(4):
        if H[i][4]%D: return None
    u=H[4][4]%D
    return u if u not in (1,D-1) else None
vecs=[]
N=8
for e in range(-1,2):
    for a in range(-N,N+1):
      for b in range(-N,N+1):
        for c in range(-N,N+1):
          for d in range(-N,N+1):
            x=(a,b,c,d,e); nn=norm(x)
            if 0<nn<=12: vecs.append(x)
print('vecs',len(vecs))
from collections import defaultdict
bynorm=defaultdict(list)
for x in vecs: bynorm[norm(x)].append(x)
vecs.sort(key=norm)
keys=sorted(bynorm)
count=0
for u1 in vecs:
    n1=norm(u1)
    for n2 in keys:
        if n1+n2>24: break
        for u2 in bynorm[n2]:
            # avoid duplicate
            if u1==u2: continue
            if dot(u1,u2): continue
            H=projH(u1,u2)
            if H is None: continue
            u=act(H)
            if u is not None:
                print('FOUND',u,n1,n2,u1,u2)
                for row in H: print(row)
                sys.exit(0)
print('none')
