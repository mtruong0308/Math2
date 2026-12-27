from sage.quadratic_forms.binary_qf import BinaryQF
from sage.matrix.constructor import Matrix
from sage.all import gcd, ZZ, Integer

def rho_with_matrix(f):
    # returns f._Rho() and T with new = f*T (same formula as _reduce_indef)
    d = f.discriminant().sqrt(prec=53)
    a = f._a; b=f._b; c=f._c
    cabs = abs(c); sign = 1 if c>0 else (-1 if c<0 else 0)
    if cabs != 0:
        if cabs >= d:
            s = sign * ((cabs + b) / (2*cabs)).floor()
        else:
            s = sign * ((d + b) / (2*cabs)).floor()
        T = Matrix(ZZ,2,2,[0,-1,1,s])
        Q = BinaryQF(c, -b + 2*s*c, c*s*s - b*s + a)
        return Q,T
    else:
        if b < 0:
            T=Matrix(ZZ,2,2,[1,0,0,-1])
            return BinaryQF(a,-b,c),T
        else:
            q,r = a.quo_rem(b)
            if 2*r > b:
                q,r = a.quo_rem(-b); q=-q
            T=Matrix(ZZ,2,2,[1,0,-q,1])
            return BinaryQF(r,b,c),T

def aut_gens_primitive(f):
    # f primitive BinaryQF indefinite, returns (M_plus or None, list det-1 gens)
    D=f.discriminant()
    # reduce f
    r,U = f._reduce_indef(transformation=True)
    # build cycle from r
    cycle=[]; mats=[]; cur=r; Um=Matrix(ZZ,2,2,[1,0,0,1])
    # collect states until cur repeats r
    forms_seen={}
    idx=0
    while cur not in forms_seen:
        forms_seen[cur]=idx
        cycle.append(cur)
        nxt,T=rho_with_matrix(cur)
        mats.append(T)
        cur=nxt
        idx+=1
        if idx>10000: raise RuntimeError('cycle long')
    # cur should equal r, but could enter cycle at different point? reduction cycle is cycle; ensure
    if cur!=r:
        # find start
        raise RuntimeError('cycle did not return to start')
    # product P = mats[0]*...*mats[L-1] in order: r*T0 = r1, r1*T1=r2 => r*(T0 T1)=r2
    P=Matrix(ZZ,2,2,[1,0,0,1])
    for T in mats: P=P*T
    # M = U^{-1} P U ? check f*M == f
    # r = f*U, r*P = r => f*U*P = f*U => f*(U*P*U^{-1}) = f
    M = U * P * U.inverse()
    assert f*M == f, ('M not auto',f,r,U,P,M)
    # check determinant 1
    assert M.det()==1
    # det -1: opposite form
    a,b,c=f._a,f._b,f._c
    fop=BinaryQF(a,-b,c)
    rop,Uop = fop._reduce_indef(transformation=True)
    # find rop in cycle
    if rop in forms_seen:
        j=forms_seen[rop]
        # r * (mats[0]...mats[j-1]) = rop
        Q=Matrix(ZZ,2,2,[1,0,0,1])
        for i in range(j): Q=Q*mats[i]
        assert r*Q == rop
        # fop*Uop = rop = r*Q = f*U*Q ; want P with fop*P=f
        Pdet = Uop * (U*Q).inverse()
        assert fop*Pdet == f, ('Pdet fail',fop*Pdet,f)
        S=Matrix(ZZ,2,2,[1,0,0,-1])
        Mdet = S*Pdet # f*S=fop, so f*Mdet=fop*Pdet=f
        assert Mdet.det()==-1
        assert f*Mdet == f
        detmins=[Mdet]
    else:
        detmins=[]
    return M, detmins
