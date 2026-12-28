import sys, itertools
sys.path.insert(0,'.')
from fractions import Fraction
from math import gcd, lcm
from cyc import Cyc, sum_roots, sqrt_int_in_cyc, cyc_conj, cyc_is_real
from metric import MG

def embed(x, N):
    """embed Cyc(x.N) into Cyc(N) assuming x.N | N"""
    assert N % x.N == 0
    factor = N // x.N
    coeff = [Fraction(0)] * N
    for k, v in enumerate(x.c):
        if v:
            coeff[(k*factor) % N] += v
    return Cyc(N, coeff)

def eq_in_common(x, y):
    """test equality of two Cyc elements in Q(zeta_lcm) via embedding; returns bool"""
    N = lcm(x.N, y.N)
    return embed(x, N) == embed(y, N)

def cyc_mul_int(x, c):
    return Cyc(x.N, [v*c for v in x.c])

def formula_tau_block(block, ell):
    """Return (num, coeff, zeta8_power, sign) representing
    tau_{2^ell}(block) = 2^{(r+ell)/2} (-1)^{(r-ell)eps(u)} zeta8^u etc.
    We'll compute the exact Cyc in Q(zeta_N) with N = lcm(8, ...)."""
    if block[0]=='C':
        _, r, u = block
        # r is exponent, u odd
        if ell < r:
            # 2^{(r+ell)/2} * (-1)^{(r-ell)eps(u)} * zeta_8^u
            eps = 1 if (u % 8 in (3,5)) else 0
            sign = (-1) ** ((r-ell)*eps)
            N = 8
            # 2^{(r+ell)/2}: if (r+ell) even integer; else integer*sqrt2
            e = r + ell
            if e % 2 == 0:
                val = Cyc(N, [Fraction(sign * 2**(e//2))])
            else:
                sq2 = sqrt_int_in_cyc(2, N)
                val = Cyc(N, [Fraction(sign * 2**((e-1)//2))]) * sq2
            val = val * Cyc.zeta(N, u % 8)
            return val
        elif ell == r:
            return Cyc(8, [Fraction(0)])
        else:
            return Cyc(8, [Fraction(2**r)])
    elif block[0]=='E':
        _, r = block
        if ell < r:
            return Cyc(8, [Fraction(2**(r+ell))])
        else:
            return Cyc(8, [Fraction(2**(2*r))])
    elif block[0]=='F':
        _, r = block
        if ell < r:
            return Cyc(8, [Fraction((-1)**(r-ell) * 2**(r+ell))])
        else:
            return Cyc(8, [Fraction(2**(2*r))])
    else:
        raise ValueError(block)

def tau_block_exact(block, ell):
    """Exact sum tau_{2^ell} via MG enumeration as Cyc in common field."""
    mg=MG.from_blocks([block])
    qv=list(mg.qvals().values())
    s,M=sum_roots(qv, 2**ell)
    return s, M

if __name__=="__main__":
    print("=== verify block Gauss sum formulas ===")
    allok=True
    # C_r(u)
    for r in range(1,7):
        us=[1,3] if r==1 else [1,3,5,7]
        for u in us:
            block=('C',r,u)
            for ell in range(0, r+2):
                s,M=tau_block_exact(block, ell)
                f=formula_tau_block(block, ell)
                # embed both in lcm
                ok = eq_in_common(s, f)
                if not ok:
                    print("FAIL C",r,u,ell,s,f); allok=False
    # E_r, F_r
    for r in range(1,5):
        for typ in ['E','F']:
            block=(typ,r)
            for ell in range(0, r+2):
                s,M=tau_block_exact(block, ell)
                f=formula_tau_block(block, ell)
                ok=eq_in_common(s,f)
                if not ok:
                    print("FAIL",typ,r,ell,s,f); allok=False
    print("all block formulas verified:", allok)

    # c(C_r(u)) = u + 4 r eps(u) mod 8 check, c(E_r)=0, c(F_r)=4r mod 8
    print("=== block c values ===")
    for r in range(1,7):
        us=[1,3] if r==1 else [1,3,5,7]
        vals=[]
        for u in us:
            g=MG.from_blocks([('C',r,u)])
            c=g.gauss_c()[0]
            eps=1 if u%8 in (3,5) else 0
            pred=(u+4*r*eps)%8
            vals.append((u,c,pred,c==pred))
        print("C_%d:"%r, vals)
    for r in range(1,5):
        for typ in ['E','F']:
            g=MG.from_blocks([(typ,r)])
            c=g.gauss_c()[0]
            pred=0 if typ=='E' else (4*r)%8
            print("%s_%d c=%d pred=%d"%(typ,r,c,pred))
