#!/usr/bin/env python3
"""Exact real spinor-norm sign for rational orthogonal matrices.

If w = v - g v has w^2 != 0, the reflection sigma_w satisfies sigma_w(v)=g v,
hence theta = sigma_w g fixes v and is orthogonal on v^perp.  Moreover
sn(g) = sn(sigma_w) sn(theta), and sn(sigma_w) = -w^2/2 in R*/squares.
Iterating gives the sign of the real spinor norm.
"""
import sympy as sp
from itertools import product

def restriction(theta,B,G):
    """Matrix of theta on the column span B (n x k)."""
    B=sp.Matrix.hstack(*B) if isinstance(B,list) else B
    H=B.T*G*B
    return sp.simplify(H.inv()*B.T*G*theta*B)

def spinor_sign(M,G):
    M=sp.Matrix(M); G=sp.Matrix(G); n=G.rows
    assert sp.simplify(M.T*G*M-G)==sp.zeros(n,n), "not an isometry"
    theta=M
    bas=[sp.eye(n).col(i) for i in range(n)]
    sign=1
    for step in range(4*n+5):
        k=len(bas)
        if k==0: return sign
        B=sp.Matrix.hstack(*bas)
        H=sp.simplify(B.T*G*B)
        C=restriction(theta,B,G)
        if C==sp.eye(k):
            return sign
        # find a rational x with (C-I)x !=0 and y=(C-I)x nonisotropic
        found=None
        # unit vectors first
        for j in range(k):
            x=sp.eye(k).col(j)
            y=(C-sp.eye(k))*x
            if y==sp.zeros(k,1): continue
            qq=(y.T*H*y)[0]
            vv=(x.T*H*x)[0]
            if qq!=0 and vv!=0:
                found=(x,y,qq); break
        if found is None:
            # search small combinations
            for coeffs in product(range(-2,3), repeat=k):
                if not any(coeffs): continue
                x=sp.Matrix(coeffs)
                y=(C-sp.eye(k))*x
                if y==sp.zeros(k,1): continue
                qq=(y.T*H*y)[0]
                vv=(x.T*H*x)[0]
                if qq!=0 and vv!=0:
                    found=(x,y,qq); break
        if found is None:
            raise RuntimeError("no nonisotropic separating vector found")
        x,y,q=found
        # ambient w = B y
        w=B*y
        qamb=sp.simplify((w.T*G*w)[0])
        assert qamb==q
        # reflection in w
        Sig=sp.eye(n)-sp.Rational(2,1)/qamb*(w*w.T*G)
        # sign contribution -q/2
        val=-sp.Rational(qamb,2)
        if val<0: sign=-sign
        theta=sp.simplify(Sig*theta)
        # theta fixes v=B*x
        v=B*x
        assert sp.simplify(theta*v-v)==sp.zeros(n,1)
        # restrict ambient space to v^perp inside current span B: solve x^T H z=0
        ns=(x.T*H).nullspace()
        Z=sp.Matrix.hstack(*ns) if ns else sp.zeros(k,0)
        bas=[sp.simplify(B*Z.col(j)) for j in range(Z.cols)]
    raise RuntimeError("iteration did not terminate")

# Self-tests: reflections and products
if __name__=='__main__':
    G=sp.diag(2,3,5)
    # reflection in e1 (square 2)
    v=sp.Matrix([1,0,0]); q=(v.T*G*v)[0]
    R=sp.eye(3)-sp.Rational(2,1)/q*(v*v.T*G)
    print('reflection square 2 sign (expect -):',spinor_sign(R,G))
    v=sp.Matrix([0,1,0]); q=(v.T*G*v)[0]
    R=sp.eye(3)-sp.Rational(2,1)/q*(v*v.T*G)
    print('reflection square 3 sign (expect -):',spinor_sign(R,G))
    # product of two positive-square reflections -> +
    v1=sp.Matrix([1,0,0]); v2=sp.Matrix([0,1,0])
    R1=sp.eye(3)-sp.Rational(2,1)/(v1.T*G*v1)[0]*(v1*v1.T*G)
    R2=sp.eye(3)-sp.Rational(2,1)/(v2.T*G*v2)[0]*(v2*v2.T*G)
    print('product of two positive-norm reflections (expect +):',spinor_sign(R1*R2,G))
    # one negative norm e.g. G diag(2,-3): reflection sign +
    G2=sp.diag(2,-3)
    v=sp.Matrix([0,1]); R=sp.eye(2)-sp.Rational(2,1)/(v.T*G2*v)[0]*(v*v.T*G2)
    print('reflection negative square (expect +):',spinor_sign(R,G2))
