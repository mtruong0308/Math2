#!/usr/bin/env python3
"""Exhaustive n=4 check: every nondegenerate exponent-2 form on (Z/2)^4 is
isometric to a diagonal D_4^r (r=0..4), or is alternating (Case I); counts
match orbit sizes, so no |Aut|=2 form exists at n=4.
"""
from itertools import product
from collections import Counter

def inv_flag(B,n):
    rows=[sum(B[i][j]<<j for j in range(n)) for i in range(n)]
    r=0
    for col in range(n):
        piv=None
        for i in range(r,n):
            if (rows[i]>>col)&1: piv=i;break
        if piv is None: continue
        rows[r],rows[piv]=rows[piv],rows[r]
        for i in range(n):
            if i!=r and ((rows[i]>>col)&1): rows[i]^=rows[r]
        r+=1
    return r==n

def beta(B,x,y,n):
    s=0
    for i in range(n):
        if (x>>i)&1:
            for j in range(n):
                if (y>>j)&1: s^=B[i][j]
    return s

def qval(c,B,n,x):
    s=0
    for i in range(n):
        if (x>>i)&1: s+=c[i]
    for i in range(n):
        if (x>>i)&1:
            for j in range(i+1,n):
                if (x>>j)&1: s+=2*B[i][j]
    return s%4

def find_orthonormal_basis(B,n):
    # backtracking over nonisotropic vectors
    noniso=[v for v in range(1,1<<n) if beta(B,v,v,n)==1]
    def rec(basis, used):
        if len(basis)==n: return basis
        for v in noniso:
            if v in used: continue
            if all(beta(B,v,b,n)==0 for b in basis):
                res=rec(basis+[v], used|{v})
                if res is not None: return res
        return None
    return rec([],set())

def diag_r(c,B,n):
    basis=find_orthonormal_basis(B,n)
    assert basis is not None
    r=0
    for v in basis:
        q=qval(c,B,n,v)
        assert q in (1,3), q
        if q==3: r+=1
    return r

def main():
    n=4
    offs=[(i,j) for i in range(n) for j in range(i+1,n)]
    counts=Counter(); total=0; alt=0; nondeg_alt=0
    for c in product(range(4), repeat=n):
        for bits in range(1<<len(offs)):
            B=[[0]*n for _ in range(n)]
            for i in range(n): B[i][i]=c[i]%2
            for idx,(i,j) in enumerate(offs):
                if (bits>>idx)&1: B[i][j]=B[j][i]=1
            if not inv_flag(B,n): continue
            total+=1
            isalt=all(B[i][i]==0 for i in range(n))
            if isalt:
                nondeg_alt+=1
            else:
                counts[diag_r(c,B,n)]+=1
    print('n=4 nondeg forms:',total)
    print('Case I alternating:',nondeg_alt,'(expected 28*16=448)')
    print('Case II diagonalization r counts:',dict(sorted(counts.items())))
    # orbit sizes: |GL_4|=20160, Aut(D_4^r): r=0/4: 24; r=1:12; r=2:8; r=3:12
    orb={0:20160//24,4:20160//24,1:20160//12,2:20160//8,3:20160//12}
    # forms isometric to D_4^0~D_4^4 have r either 0 or 4 -> combined count 840
    exp={('0or4',):orb[0],1:orb[1],2:orb[2],3:orb[3]}
    got={'0or4':counts[0]+counts[4],1:counts[1],2:counts[2],3:counts[3]}
    print('orbit-size prediction:',exp)
    print('actual counts:        ',got)
    assert nondeg_alt==448
    assert got['0or4']==840 and got[1]==1680 and got[2]==2520 and got[3]==1680
    print('All n=4 assertions passed: only orbits D_4^0~D_4^4 (Aut 24), D_4^1 (12), D_4^2 (8), D_4^3 (12),')
    print('plus the two alternating Case I orbits; minimum |Aut| is 8.')
if __name__=='__main__':
    main()
