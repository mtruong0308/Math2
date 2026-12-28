from fractions import Fraction
import math,sys
def bil(x,y): return x[0]*y[1]+x[1]*y[0]+x[2]*y[3]+x[3]*y[2]
def Jy(v): return [v[1],v[0],v[3],v[2]]
def Amat(y,v,sign,c):
    n=bil(y,y); m=bil(v,v); Y=Jy(y); V=Jy(v)
    return [[ (Fraction(sign if i==j else 0) - Fraction(sign+c,n)*y[i]*Y[j] - Fraction(sign*2,m)*v[i]*V[j]) for j in range(4)] for i in range(4)]
def isint(A): return all(x.denominator==1 for row in A for x in row)
for s in [3,8,18,23,33,38]:
    p=(8*s+1)//5; c=16*s+1
    y=(-5*s,1,0,0)
    found=None
    B=20 if s<=8 else 12
    for k in range(-B,B+1):
      for a in range(-B,B+1):
        for b in range(-B,B+1):
          v=(5*s*k,k,a,b)
          if v==(0,0,0,0): continue
          if math.gcd(math.gcd(abs(v[0]),abs(v[1])),math.gcd(abs(v[2]),abs(v[3])))!=1: continue
          m=bil(v,v)
          if m==0: continue
          for sign in (1,-1):
            A=Amat(y,v,sign,c)
            if isint(A):
              found=(v,sign,m,A);break
          if found: break
        if found: break
      if found: break
    print('s',s,'p',p,'found',None if not found else (found[0],found[1],found[2]), flush=True)
    if found and p in (13,29):
      for row in found[3]: print([int(x) for x in row])
