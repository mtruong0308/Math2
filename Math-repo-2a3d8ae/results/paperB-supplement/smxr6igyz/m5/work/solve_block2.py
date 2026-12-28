from fractions import Fraction
import math
p=5; d=16*p; c=49
def bil(x,y): return x[0]*y[1]+x[1]*y[0]+x[2]*y[3]+x[3]*y[2]
def Jy(v): return [v[1],v[0],v[3],v[2]]
def A_matrix(y,v,sign):
    n=bil(y,y); m=bil(v,v) if v is not None else 1
    Y=Jy(y); V=Jy(v) if v is not None else None
    A=[]
    for i in range(4):
        row=[]
        for j in range(4):
            val=Fraction(sign if i==j else 0)
            val -= Fraction(sign+c, n)*y[i]*Y[j]
            if v is not None:
                val -= Fraction(sign*2, m)*v[i]*V[j]
            row.append(val)
        A.append(row)
    return A
def isint(A): return all(x.denominator==1 for row in A for x in row)
y=(-15,1,0,0)
n=bil(y,y); print('n',n)
# B=+I / -I
for sign in (1,-1):
    A=A_matrix(y,None,sign)
    print('B',sign,'int?',isint(A), A)
# reflections v=(15*v2, v2, v3,v4)? <v,y>=v1*1+v2*(-15)=0 => v1=15 v2
for v2 in range(-10,11):
  for v3 in range(-15,16):
    for v4 in range(-15,16):
      v=(15*v2,v2,v3,v4)
      if v==(0,0,0,0): continue
      if math.gcd(math.gcd(abs(v[0]),abs(v[1])),math.gcd(abs(v[2]),abs(v[3])))!=1: continue
      m=bil(v,v)
      if m==0: continue
      for sign in (1,-1):
        A=A_matrix(y,v,sign)
        if isint(A):
          print('FOUND',v,sign,'m',m)
          for row in A: print([int(x) for x in row])
          raise SystemExit
print('none')
