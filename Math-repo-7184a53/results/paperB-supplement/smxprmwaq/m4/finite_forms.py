#!/usr/bin/env python3
"""Exact enumeration for H_3, H_5, Q and first lattice models."""
from fractions import Fraction
from itertools import product
from math import gcd

def mat_mul(A,B):
    n=len(A); m=len(B[0]); k=len(B)
    return tuple(tuple(sum(A[i][t]*B[t][j] for t in range(k)) for j in range(m)) for i in range(n))
def mat_neg(A): return tuple(tuple(-x for x in row) for row in A)
def mat_T(A): return tuple(zip(*A))
def eye(n): return tuple(tuple(1 if i==j else 0 for j in range(n)) for i in range(n))
def mat_pow(A,k):
    n=len(A); R=eye(n)
    if k<0: raise ValueError
    while k:
        if k&1: R=mat_mul(R,A)
        A=mat_mul(A,A); k//=2
    return R
def det(A):
    n=len(A); M=[list(r) for r in A]; sign=1; prev=1
    if n==1: return M[0][0]
    for k in range(n-1):
        if M[k][k]==0:
            for i in range(k+1,n):
                if M[i][k]!=0:
                    M[k],M[i]=M[i],M[k]; sign=-sign; break
            else: return 0
        piv=M[k][k]
        for i in range(k+1,n):
            for j in range(k+1,n):
                M[i][j]=(M[i][j]*piv-M[i][k]*M[k][j])//prev
        prev=piv
        for i in range(k+1,n): M[i][k]=0
    return sign*M[n-1][n-1]
def preserves(A,G): return mat_mul(mat_mul(mat_T(A),G),A)==G
def closure(gens,n):
    I=eye(n); seen={I}; stack=[I]
    while stack:
        x=stack.pop()
        for g in gens:
            y=mat_mul(x,g)
            if y not in seen: seen.add(y); stack.append(y)
    return sorted(seen)

def aut_H(p):
    out=[]
    for a,b,c,d in product(range(p),repeat=4):
        if (a*d-b*c)%p==0: continue
        ok=True
        for x,y in product(range(p),repeat=2):
            X=(a*x+b*y)%p; Y=(c*x+d*y)%p
            if (X*Y - x*y)%p: ok=False; break
        if ok: out.append(((a,b),(c,d)))
    return out

def aut_diag_form(p):
    out=[]
    for a,b,c,d in product(range(p),repeat=4):
        if (a*d-b*c)%p==0: continue
        ok=True
        for x,y in product(range(p),repeat=2):
            X=(a*x+b*y)%p; Y=(c*x+d*y)%p
            if ((X*X+Y*Y)-(x*x+y*y))%p: ok=False; break
        if ok: out.append(((a,b),(c,d)))
    return out

def mod_mat_mul(A,B,p):
    return (((A[0][0]*B[0][0]+A[0][1]*B[1][0])%p,(A[0][0]*B[0][1]+A[0][1]*B[1][1])%p),
            ((A[1][0]*B[0][0]+A[1][1]*B[1][0])%p,(A[1][0]*B[0][1]+A[1][1]*B[1][1])%p))
def mod_order(A,p):
    I=((1,0),(0,1)); X=I
    for k in range(1,100):
        X=mod_mat_mul(X,A,p)
        if X==I: return k
    return None

def gauss_sum_c(p,qfun):
    import cmath, math
    s=sum(cmath.exp(2j*math.pi*qfun((x,y))/p) for x in range(p) for y in range(p))
    tau=s/p
    c=round((cmath.phase(tau)/(2*math.pi))*8)%8
    return c,tau,s

def main():
    print('=== Aut(H_p) and Aut(Q) ===')
    for p in (3,5):
        aut=aut_H(p)
        print('H_',p,'|Aut|=',len(aut),'elements=',aut)
        orders={}
        for M in aut:
            o=mod_order(M,p); orders[o]=orders.get(o,0)+1
        print(' order distribution',orders)
        c,tau,s=gauss_sum_c(p,lambda v:v[0]*v[1])
        print(' Brown c=',c,'tau=',tau)
    autQ=aut_diag_form(3)
    print('Q |Aut|=',len(autQ),'elements=',autQ)
    orders={}
    for M in autQ:
        o=mod_order(M,3); orders[o]=orders.get(o,0)+1
    print(' order distribution',orders)
    c,tau,s=gauss_sum_c(3,lambda v:(v[0]*v[0]+v[1]*v[1]))
    print(' Brown c=',c,'tau=',tau)
    antis=[]
    for M in product(range(3),repeat=4):
        A=((M[0],M[1]),(M[2],M[3])); Mt=mat_T(A)
        Z=mod_mat_mul(mod_mat_mul(Mt,A,3),((1,0),(0,1)),3)
        if Z==((2,0),(0,2)): antis.append(A)
    print('anti-isometries Q->-Q count',len(antis),antis)
    print('their orders',[mod_order(A,3) for A in antis])
    print('order8 examples',[A for A in antis if mod_order(A,3)==8])
    print('anti-involutions?',[A for A in antis if mod_order(A,3)==2])
    A=((1,1),(1,2)); print('A=[[1,1],[1,-1]] check q(Av)=-q(v):',[((A[0][0]*x+A[0][1]*y)**2+(A[1][0]*x+A[1][1]*y)**2 + (x*x+y*y))%3 for x,y in product(range(3),repeat=2)])

    print('\n=== L_p=[[0,p],[p,0]]: O(L_p) ===')
    for p in (3,5):
        G=((0,p),(p,0)); opts=[]
        for a,b,c,d in product(range(-2,3),repeat=4):
            M=((a,b),(c,d))
            if abs(det(M))==1 and preserves(M,G): opts.append(M)
        print('L_',p,'O(L)=',opts)
        # images on discrim coords (b,a) as (d1*b,d2*a), top-left blocks
        for M in opts:
            print('  M',M,'top-left mod p',((M[0][0]%p,M[0][1]%p),(M[1][0]%p,M[1][1]%p)))

if __name__=='__main__': main()
