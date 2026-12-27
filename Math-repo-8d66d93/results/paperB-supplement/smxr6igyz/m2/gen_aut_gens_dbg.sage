import json, sys
from sage.quadratic_forms.binary_qf import BinaryQF
from sage.matrix.constructor import Matrix
from sage.all import gcd, ZZ

def rho_with_matrix(f):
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
    D=f.discriminant()
    if D.sqrt().is_integer():
        # split case: SO = {+-I}; test opposite equivalence and find det -1 by search
        a,b,c=f._a,f._b,f._c
        fop=BinaryQF(a,-b,c)
        if not f.is_equivalent(fop, proper=True):
            return None, []
        # find explicit det -1 isometry by brute search over trace0 matrices
        # M=[[al,be],[ga,-al]], al^2+be*ga=1; bound search
        H = Matrix(ZZ,2,2,[2*a,b,b,2*c])
        for bound in [20, 100, 1000]:
            for al in range(-bound,bound+1):
                # be*ga = 1-al^2
                val=1-al*al
                for be in range(-bound,bound+1):
                    if be==0:
                        if val!=0: continue
                        # ga free; try small
                        gas=range(-bound,bound+1)
                    else:
                        if val % be !=0: continue
                        ga=val//be
                        if abs(ga)>bound: continue
                        gas=[ga]
                    for ga in gas:
                        M=Matrix(ZZ,2,2,[al,be,ga,-al])
                        if H*M == (M.inverse().transpose()*H) if False else True:
                            pass
                        # check M^T H M=H using M*? condition: M^T H M = H => H M = M^{-T} H; compute directly
                        if M.transpose()*H*M == H:
                            return None, [M]
            # end bound
        raise RuntimeError('split but no det-1 found')
    r,U = f._reduce_indef(transformation=True)
    cycle=[]; mats=[]; cur=r; forms_seen={}
    idx=0
    while cur not in forms_seen:
        forms_seen[cur]=idx
        cycle.append(cur)
        nxt,T=rho_with_matrix(cur)
        mats.append(T)
        cur=nxt; idx+=1
        if idx>20000: raise RuntimeError('cycle long')
    if cur!=r: raise RuntimeError('cycle not return')
    P=Matrix(ZZ,2,2,[1,0,0,1])
    for T in mats: P=P*T
    M = U * P * U.inverse()
    assert f*M == f
    assert M.det()==1
    a,b,c=f._a,f._b,f._c
    fop=BinaryQF(a,-b,c)
    rop,Uop = fop._reduce_indef(transformation=True)
    detmins=[]
    if rop in forms_seen:
        j=forms_seen[rop]
        Q=Matrix(ZZ,2,2,[1,0,0,1])
        for i in range(j): Q=Q*mats[i]
        assert r*Q == rop
        Pdet = Uop * (U*Q).inverse()
        assert fop*Pdet == f
        S=Matrix(ZZ,2,2,[1,0,0,-1])
        Mdet = S*Pdet
        assert Mdet.det()==-1 and f*Mdet == f
        detmins=[Mdet]
    return M, detmins

forms=json.load(open('forms_D600.json'))
out={}
for D,a,b,c in forms:
    g=gcd(gcd(abs(a),abs(b)),abs(c))
    f0=BinaryQF([a//g,b//g,c//g])
    try:
        M,dm=aut_gens_primitive(f0)
    except Exception as e:
        print('FAIL',D,a,b,c,'g',g,'f0',f0, e); raise
    key=f'{a},{b},{c}'
    out[key]={'g':int(g),'Mplus':[int(x) for x in M.list()] if M is not None else None,
              'detminus':[[int(x) for x in X.list()] for X in dm]}
json.dump(out,open('aut_gens_D600.json','w'))
print('done',len(out))
