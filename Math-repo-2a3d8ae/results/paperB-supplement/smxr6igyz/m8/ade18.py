from sage.all import *
from math import factorial
from collections import Counter

def comp_info(name):
    if name[0]=='A':
        n=int(name[1:]); return n, n+1, (1 if n==1 else 2)
    if name[0]=='D':
        n=int(name[1:]); return n, 4, (6 if n==4 else 2)
    if name=='E6': return 6,3,2
    if name=='E7': return 7,2,1
    if name=='E8': return 8,1,1

def weyl(name):
    if name[0]=='A':
        n=int(name[1:]); return factorial(n+1)
    if name[0]=='D':
        n=int(name[1:]); return 2**(n-1)*factorial(n)
    return {'E6':51840,'E7':2903040,'E8':696729600}[name]

comps=[]
for n in range(1,19): comps.append((f'A{n}',n,n+1))
for n in range(4,19): comps.append((f'D{n}',n,4))
for nm,r,d in [('E6',6,3),('E7',7,2),('E8',8,1)]: comps.append((nm,r,d))

res=[]
def rec(start, rem, cur, det):
    if rem==0:
        if det%4==0:
            q=det//4
            m=int(q**0.5)
            if m*m==q:
                res.append((tuple(cur),det,m))
        return
    for i in range(start,len(comps)):
        nm,rk,d=comps[i]
        if rk<=rem and det*d<=2**18:
            rec(i,rem-rk,cur+[nm],det*d)
rec(0,18,[],1)
print('num ADE types det=4m^2:',len(res))
from collections import Counter
bym=Counter(m for _,_,m in res)
print('by m:',sorted(bym.items()))
# compute |O(R)| and 1/|O(R)|
tot=0
for comps_,det,m in res:
    W=1
    for c in comps_: W*=weyl(c)
    cnt=Counter(comps_)
    Out=1
    for c,mult in cnt.items():
        _,_,oi=comp_info(c); Out*=oi**mult*factorial(mult)
    tot += QQ(1)/(W*Out)
print('sum_R 1/|O(R)| =', tot, float(tot))
print('mass =', QQ(692319119)/QQ(15105094674429247488000), float(QQ(692319119)/QQ(15105094674429247488000)))
print('ratio mass/sum =', float(QQ(692319119)/QQ(15105094674429247488000)/tot))
# print largest contributors
arr=[]
for comps_,det,m in res:
    W=1
    for c in comps_: W*=weyl(c)
    cnt=Counter(comps_)
    Out=1
    for c,mult in cnt.items():
        _,_,oi=comp_info(c); Out*=oi**mult*factorial(mult)
    arr.append((Q(int(det)),m,comps_,W*Out))
arr.sort(key=lambda x: x[0]*0+x[3])
for det,m,cs,O in sorted(arr, key=lambda x: -(1.0/x[3]))[:25]:
    print(f'1/|O|={1/float(O):.3e} det={det} m={m} O={O} {cs}')
