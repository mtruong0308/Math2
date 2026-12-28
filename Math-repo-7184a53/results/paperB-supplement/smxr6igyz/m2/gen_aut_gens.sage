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
        # split case: SO = {+-I}; find det -1 isometry by swapping isotropic lines
        a,b,c=f._a,f._b,f._c
        d=D.sqrt()
        # find two primitive isotropic vectors v1,v2
        def prim(x,y):
            g=gcd(abs(x),abs(y))
            return (x//g,y//g) if g!=0 else (x,y)
        if a!=0:
            # roots (-b +- d)/(2a); line vector (num, 2a) reduced
            x1=(-b+d); y1=2*a
            x2=(-b-d); y2=2*a
        else:
            # f=y(bx+cy): lines x=0 -> (0,1) and bx+cy=0 -> (c,-b)
            x1,y1=1,0
            x2,y2=c,-b
        v1=prim(x1,y1); v2=prim(x2,y2)
        # matrix V columns v1,v2
        V=Matrix(ZZ,2,2,[v1[0],v2[0],v1[1],v2[1]])
        if V.det()==0:
            return None, []
        Vinv=V.inverse()
        detmins=[]
        for s1 in (1,-1):
            for s2 in (1,-1):
                Vp=Matrix(QQ,2,2,[s1*v2[0],s2*v1[0],s1*v2[1],s2*v1[1]])
                Mq=Vp*Vinv
                if all(x.denominator()==1 for x in Mq.list()):
                    M=Matrix(ZZ,2,2,[ZZ(x) for x in Mq.list()])
                    if M.det() in (1,-1) and f*M==f:
                        if M.det()==-1: detmins.append(M)
                        break
            if detmins: break
        # dedupe
        if detmins:
            return None, [detmins[0]]
        return None, []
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
    M,dm=aut_gens_primitive(f0)
    key=f'{a},{b},{c}'
    out[key]={'g':int(g),'Mplus':[int(x) for x in M.list()] if M is not None else None,
              'detminus':[[int(x) for x in X.list()] for X in dm]}
json.dump(out,open('aut_gens_D600.json','w'))
print('done',len(out))
