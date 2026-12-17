from fractions import Fraction
from itertools import product
from collections import defaultdict
exec(open('scripts/examples.py').read().split('# Q0')[0])

mods=[4,4]
els=elements(mods)
A=auts(mods)

def make_q(a1,a2,c):
    # q(e1)=a1/4? let's use Fractions directly
    def q(v):
        x,y=v
        return (x*x*a1 + y*y*a2 + x*y*c) % 1
    return q

# test all a1,a2,c in 1/4 Z/Z with b matrix nondegenerate
vals=[Fraction(k,4)%1 for k in range(4)]
classes=[]
seen=set()
for a1,a2,c in product(vals,repeat=3):
    # polar b(e1,e1)=2a1, b(e2,e2)=2a2, b(e1,e2)=c
    # matrix B=[[2a1,c],[c,2a2]] in 1/4 units: 2a1*4 = 8a1 = 2*(a1*4) ; let's compute determinant
    # nondegenerate over Z/4: det(B) unit mod 1, i.e. det*16? Compute det mod 1 via 4x scaled matrix
    b11=(2*a1)%1; b22=(2*a2)%1; b12=c
    # scale by 4: entries in Z/4
    M=[[int(b11*4)%4, int(b12*4)%4],[int(b12*4)%4, int(b22*4)%4]]
    det=(M[0][0]*M[1][1]-M[0][1]*M[1][0])%4
    if det%2==0: continue
    q=make_q(a1,a2,c)
    key=tuple((q(v),) for v in els)
    # canonicalize orbit
    orb=set()
    for f in A:
        qf=tuple((q(f[v])%1) for v in els)
        orb.add(qf)
    canon=min(orb)
    if canon not in seen:
        seen.add(canon)
        # description
        classes.append((a1,a2,c,canon))
print("number of classes:",len(classes))
for a1,a2,c,canon in classes:
    # count values
    from collections import Counter
    cnt=Counter(canon)
    print("q(e1),q(e2),b(e1,e2)=",a1,a2,c,"dist",dict(sorted(cnt.items())))
