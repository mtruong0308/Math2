from fqm import *
from explore1 import all_bilinear_forms
from fractions import Fraction
from math import gcd
from itertools import product

def bil_reps(mods):
    auts=aut_group(mods)
    reps=[]
    for F in all_bilinear_forms(mods):
        if not any(is_isometric_quad(F,R,auts=auts) for R in reps):
            reps.append(F)
    return reps, auts

def mods_of(F):
    return F.mods

# test F_r vs E_r for small r
for r in [1,2]:
    Fr=bil_F(r); Er=bil_E(r)
    au=aut_group(Fr.mods)
    print('F',r,'isometric E',r, is_isometric_quad(Fr,Er,auts=au))
    print('F',r,'nondeg',Fr.is_nondegenerate(),'E',Er.is_nondegenerate())

# list block sums of order 2,4,8,16 and match reps
def block_list(order):
    # return list of (name, Form) bilinear block sums with total size order
    out=[]
    # cyclic blocks sizes 2^r
    # generate multisets of blocks with total exponent e=log2(order)
    e=order.bit_length()-1
    blocks=[('A1',bil_cyclic(1,1)),('A2(1)',bil_cyclic(2,1)),('A2(3)',bil_cyclic(2,3)),
            ('A3(1)',bil_cyclic(3,1)),('A3(3)',bil_cyclic(3,3)),('A3(5)',bil_cyclic(3,5)),('A3(7)',bil_cyclic(3,7)),
            ('F1',bil_F(1)),('F2',bil_F(2)),('F3',bil_F(3))]
    exps={'A1':1,'A2(1)':2,'A2(3)':2,'A3(1)':3,'A3(3)':3,'A3(5)':3,'A3(7)':3,'F1':2,'F2':4,'F3':6}
    def rec(idx, remaining, acc):
        if remaining==0:
            out.append((tuple(acc), direct_sum_list([b for _,b in acc]) if acc else Form([], [], 'bil')))
            return
        if idx>=len(blocks): return
        name,b=blocks[idx]; ex=exps[name]
        # skip
        rec(idx+1, remaining, acc)
        # take mult
        k=1
        while ex*k<=remaining:
            rec(idx+1, remaining-ex*k, acc+[(name,b)]*k)
            k+=1
    # only keep if total exponent exactly e; need zero-size form when e=0
    rec(0, e, [])
    return out

# instead simply test specific relations:
def test_iso(F1,F2):
    if F1.mods!=F2.mods: return False
    return is_isometric_quad(F1,F2,auts=aut_group(F1.mods))

# express reps order 8,16 in blocks by brute compare
for order in [2,4,8,16]:
    groups=[]
    # partitions of e into powers
    from sympy.utilities.iterables import partitions
    e=order.bit_length()-1
    # generate abelian groups of order 2^e as tuples of exponents
    def groups_of_exp(e, maxpart=None):
        if maxpart is None: maxpart=e
        if e==0: return [()]
        res=[]
        for first in range(min(e,maxpart),0,-1):
            for rest in groups_of_exp(e-first, first):
                res.append((first,)+rest)
        return res
    print('==== order',order)
    for exps in groups_of_exp(e):
        mods=tuple(2**x for x in exps)
        reps,auts=bil_reps(mods)
        print(' group',mods,'bil classes',len(reps))
        for R in reps:
            # find block expression in terms of A_r(u), F_r among small blocks
            print('   rep',[[str(x) for x in row] for row in R.Q])
