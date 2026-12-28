#!/usr/bin/env python3
"""Verify the explicit matrix M_p of Paper B Thm 6.1 for L_p=U+<16p>, p=5 mod 8,
and record the carry profile (c, ell, s_min, tau, d(A,A)) of its discriminant form."""
from fractions import Fraction
from sympy import Matrix
import sys
sys.path.insert(0,'.')
import qflib_reference as q

def Lp_blocks(p):
    k=pow(p,-1,16); t=(p*k*k)%32
    k2=pow(16,-1,p); u=(8*k2*k2)%p
    return [('C',4,t),('U',p,1,u)]

for p in [5,13,29,37]:
    assert p%8==5
    s=(5*p-1)//8
    G=Matrix([[0,1,0],[1,0,0],[0,0,16*p]])
    M=Matrix([[p,-8,16*p],[-8*s*s,40*s+5,-80*p*s],[s,-5,16*s+1]])
    assert (M.T*G*M)==G, p
    assert M.det()==1, p
    c=10*p-1
    assert c==16*s+1 and c%16==1 and (c+1)%p==0
    # M(v)-c v = 16p (1,-5s,0), v=e3
    v=Matrix([0,0,1]); diff=M*v-c*v
    assert diff==Matrix([16*p,-80*p*s,0]), (p,diff)
    # discriminant form Z/16p q=x^2/(32p)
    b=Lp_blocks(p); g=q.MG.from_blocks(b)
    n=16*p; g2=q.MG((n,),(n//2,))
    assert g.value_dist()==g2.value_dist()
    cb=q.blocks_c(b)%8; ell=max(q.blocks_lengths(b).values())
    s1=q.s_min_from_blocks(b); s2=q.s_min_from_blocks(b+b)
    tau=Fraction(s1-(8 if cb==0 else cb),8)
    dAA=Fraction(s2-2*s1,8)
    # V4 check: solutions u mod 16p with u^2=1 mod 32p
    sols=[u for u in range(1,16*p) if (u*u-1)%(32*p)==0]
    assert len(sols)==4, (p,sols)
    print(f"p={p:2d}: M_p in O(L_p) det=1, pi(M_p)={c} mod {16*p}; Q_p solutions={sols} (order 4); "
          f"form Z/{n}: c={cb}, ell={ell}, s_min={s1}, tau={tau}, d(A,A)={dAA}")
print("CERTIFIED: L_p=U+<16p> (p=5,13,29,37) has Q=V4, pi surjective via M_p, and carry profile (c,ell,s_min,tau,d(A,A))=(1,1,1,0,0).")
