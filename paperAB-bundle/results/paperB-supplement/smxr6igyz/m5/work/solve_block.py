from fractions import Fraction
import itertools, math
p=5; d=16*p; c=49
# J for U^2 bilinear norm 2(ab+cd)
J=[[0,1,0,0],[1,0,0,0],[0,0,0,1],[0,0,1,0]]
def bil(x,y): return x[0]*y[1]+x[1]*y[0]+x[2]*y[3]+x[3]*y[2]
# y solutions norm=(1-c^2)/d=-30 => 2(ab+cd)=-30 => ab+cd=-15
ys=[]
for a in range(-15,16):
 for b in range(-15,16):
  for cc in range(-15,16):
   for dd in range(-15,16):
    if a*b+cc*dd==-15:
     ys.append((a,b,cc,dd))
print('num y',len(ys))
# unique primitive up to sign maybe first few
ys=[y for y in ys if math.gcd(math.gcd(abs(y[0]),abs(y[1])),math.gcd(abs(y[2]),abs(y[3])))==1]
print('primitive y',len(ys), ys[:10])

def matrix_A(y, v, sign, c):
    n=bil(y,y); m=bil(v,v)
    # A = sign*I + ((c - sign? derive)) ...
    # B=sign reflection? Let's derive formula: A = sign*(I - 2 vv^TJ/m) + term on y to get -c
    # General on V B(e)=sign*(e - 2(e,v)/m v). On y eigenvalue -c.
    # A w = B(w_perp) - c a y, w_perp=w-a y, a=(w,y)/n
    # B(w-a y)=sign*(w-a y -2(w,v)/m v)
    # A w= sign*w - sign*a y - sign*2(w,v)/m v - c*a y
    # = sign I - sign*(2/m) v v^T J - (sign+c)*(1/n) y y^T J
    # Here sign=+1 means B=reflection; sign=-1 means B=-reflection.
    A=[[Fraction(0) for _ in range(4)] for _ in range(4)]
    # y^T J row components: (Jy)_j = bil? row y^T J = [y1?]
    Jy=[y[1],y[0],y[3],y[2]]
    Jv=[v[1],v[0],v[3],v[2]]
    for i in range(4):
      for j in range(4):
        val=Fraction(sign if i==j else 0)
        val -= Fraction(sign*(sign+c), n) * y[i]*Jy[j]  # Wait sign*(sign+c)? Let's rederive: -sign*a y coefficient -sign/n*(w,y)y -c/n*(w,y)y = -(sign+c)/n y(w,y) ! NOT multiplied by sign on c.
        # Actually B(w-a y)=sign*w - sign*a y -...; -c a y -> -(sign+c) a y = +(sign+c)/n (w,y) y (since a=(w,y)/n)
        # I put sign*(sign+c) wrong. fix:
        val=Fraction(sign if i==j else 0)
        val += Fraction(sign+c, n) * y[i]*Jy[j]
        val -= Fraction(sign*2, m) * v[i]*Jv[j]
        A[i][j]=val
    return A
# check derivation later
found=[]
# y=(-15,1,0,0) first
for y in ys:
    # ensure maybe y first component? choose all primitive y
    # V basis solutions <v,y>=0. Solve brute v small; general constraints.
    y1,y2,y3,y4=y
    # <v,y>=v1*y2+v2*y1+v3*y4+v4*y3=0
    # brute v in [-12,12]^4 satisfying
    for v1 in range(-12,13):
      for v2 in range(-12,13):
        for v3 in range(-12,13):
          # solve v4*y3 = -(v1*y2+v2*y1+v3*y4)
          rem=-(v1*y2+v2*y1+v3*y4)
          if y3!=0:
            if rem%y3 !=0: continue
            v4=rem//y3
            if abs(v4)>12: continue
            v=(v1,v2,v3,v4)
            if bil(v,v)==0: continue
            if math.gcd(math.gcd(abs(v1),abs(v2)),math.gcd(abs(v3),abs(v4)))!=1: continue
            for sign in (1,-1):
              A=matrix_A(y,v,sign,c)
              if all(x.denominator==1 for row in A for x in row):
                print('FOUND', y,v,sign)
                for row in A: print([int(x) for x in row])
                found.append((y,v,sign))
                raise SystemExit
          else:
            if rem!=0: continue
            v4 in range(-12,13)
print('none found',len(found))
