from fractions import Fraction
import itertools, sys
p=5; D=16*p
# G bilinear matrix for basis e1,f1,e2,f2,v: norm x^T G x
G=[[0,1,0,0,0],[1,0,0,0,0],[0,0,0,1,0],[0,0,1,0,0],[0,0,0,0,D]]
def dot(x,y):
    return x[0]*y[1]+x[1]*y[0]+x[2]*y[3]+x[3]*y[2]+D*x[4]*y[4]
def norm(x): return dot(x,x)

def proj_matrix(u1,u2):
    # U 5x2, M=U^T G U diag actually if orthogonal
    m1=norm(u1); m2=norm(u2)
    if m1==0 or m2==0 or dot(u1,u2)!=0: return None
    # P_+ = u1 u1^T G/m1 + u2 u2^T G/m2
    H=[[0]*5 for _ in range(5)]
    for i in range(5):
        for j in range(5):
            # (2P - I)_{ij}
            val=Fraction(2*u1[i]* (G[j][0]*u1[0]+G[j][1]*u1[1]+G[j][2]*u1[2]+G[j][3]*u1[3]+G[j][4]*u1[4]), m1) + \
                Fraction(2*u2[i]* (G[j][0]*u2[0]+G[j][1]*u2[1]+G[j][2]*u2[2]+G[j][3]*u2[3]+G[j][4]*u2[4]), m2)
            if i==j: val-=1
            if val.denominator!=1: return None
            H[i][j]=int(val)
    return H

def act(H):
    # last column constraints
    for i in range(4):
        if H[i][4]%D!=0: return None
    u=H[4][4]%D
    # action scalar should satisfy u^2=1 mod2D
    # but guaranteed if isom
    if u not in (1,D-1):
        return u
    return None

# generate vectors small
vecs=[]
N=12
for e in range(-2,3):
    base=D*e*e
    # norm=ab+cd+base; want positive <=30 perhaps and coords
    for a in range(-N,N+1):
      for b in range(-N,N+1):
        for c in range(-N,N+1):
          for d in range(-N,N+1):
            x=(a,b,c,d,e)
            nn=norm(x)
            if 0<nn<=20:
                vecs.append(x)
print('vecs',len(vecs),file=sys.stderr)
# unique by maybe
# sort by norm
vecs.sort(key=norm)
from collections import defaultdict
bynorm=defaultdict(list)
for x in vecs:
    bynorm[norm(x)].append(x)
keys=sorted(bynorm)
for idx,u1 in enumerate(vecs[:5000]):
    n1=norm(u1)
    for n2 in keys:
        if n1+n2>40: break
        for u2 in bynorm[n2]:
            if dot(u1,u2)==0:
                H=proj_matrix(u1,u2)
                if H is not None:
                    u=act(H)
                    if u is not None:
                        print('FOUND',u,norm(u1),norm(u2),u1,u2)
                        for row in H: print(row)
                        sys.exit(0)
print('none')
