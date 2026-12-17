#!/usr/bin/env python3
"""Trace-profile lower bounds for block sections after +U stabilisation."""
from itertools import product
import contextlib,io,runpy

# O(U)= {I,-I,S,-S}=V4. traces:
trU={(0,0):2,(1,0):-2,(0,1):0,(1,1):0}

def count_h3_u():
    # Q=V4, two generators. O(U) additive F2^2.
    vals=set()
    for f1,f2 in product(trU.keys(),repeat=2):
        f3=((f1[0]+f2[0])%2,(f1[1]+f2[1])%2)
        vals.add((trU[f1],trU[f2],trU[f3]))
    return len(vals),sorted(vals)

def count_q_u():
    # get 60 sections/4 reps from a2a2_sections namespace
    with contextlib.redirect_stdout(io.StringIO()):
        ns=runpy.run_path('a2a2_sections.py')
    ff=ns['ff']; pairs=ns['pairs']; orbits=ns['orbits']
    def trm(M): return sum(M[i][i] for i in range(len(M)))
    base=[]
    for orb in orbits:
        A,B=pairs[orb[0]]; AA=ff.mat_mul(A,A); AAA=ff.mat_mul(AA,A)
        elems=[]
        for j in range(2):
            for i in range(4):
                P=ff.mat_pow(A,i)
                if j: P=ff.mat_mul(P,B)
                elems.append(P)
        base.append([trm(e) for e in elems])
    # Hom(D8,V4): images of r,s arbitrary (target exponent 2 abelian).
    vals=set()
    for fr,fs in product(trU.keys(),repeat=2):
        for st in base:
            tot=[]; idx=0
            for j in range(2):
                for i in range(4):
                    v=((fr[0]*(i%2)+fs[0]*(j%2))%2,(fr[1]*(i%2)+fs[1]*(j%2))%2)
                    tot.append(st[idx]+trU[v]); idx+=1
            vals.add(tuple(tot))
    return len(vals)
if __name__=='__main__':
    n,_=count_h3_u(); print('L3+U distinct block trace profiles:',n)
    print('A2+A2+U distinct block trace profiles:',count_q_u())
