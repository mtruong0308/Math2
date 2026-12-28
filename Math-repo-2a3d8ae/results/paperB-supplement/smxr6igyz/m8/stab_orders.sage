from sage.all import *
import json
from math import factorial
from collections import Counter

data=json.load(open('explore18c_state.json'))
# root systems copied from classify output parse? recompute quickly from hardcode
rootsys = [
 [('D',18)], [('D',10),('E',8)], [('E',8),('E',8),('A',1),('A',1)],
 [('A',15),('A',3)], [('D',12),('D',6)], [('E',7),('E',7),('D',4)],
 [('A',11),('E',6)], [('D',10),('E',7),('A',1)], [('D',16),('A',1),('A',1)],
 [('D',8),('D',8),('A',1),('A',1)], [('D',6),('D',6),('D',6)], [('A',9),('A',9)], [('A',17),('A',1)]
]
def weyl(c):
    t,n=c
    if t=='A': return factorial(n+1)
    if t=='D': return 2**(n-1)*factorial(n)
    if t=='E' and n==6: return 51840
    if t=='E' and n==7: return 2903040
    if t=='E' and n==8: return 696729600
def out_i(c):
    t,n=c
    if t=='A': return 1 if n==1 else 2
    if t=='D': return 6 if n==4 else 2
    if t=='E' and n==6: return 2
    if t=='E' and n in (7,8): return 1
def norm(c):
    t,n=c
    return (t, n)
for i,(d,rs) in enumerate(zip(data,rootsys)):
    W=1
    for c in rs: W*=weyl(c)
    Out=1
    cnt=Counter(norm(c) for c in rs)
    for c,m in cnt.items(): Out*=out_i(c)**m*factorial(m)
    aut=int(d['aut'])
    q,r=divmod(aut,W)
    print(f'class {i+1}: aut={aut} W={W} quotient={q} rem={r} Out={Out} StabOut_est={aut/W} W|aut={aut%W==0}')
