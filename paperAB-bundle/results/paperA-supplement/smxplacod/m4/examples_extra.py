import sys, itertools
sys.path.insert(0,'.')
from fractions import Fraction
from metric import MG, canonicalize
from cyc import sum_roots, cyc_is_real, cyc_conj, gauss_c_list
from lattice import lattice_mg, signature, det

def apply(g, sigma, x):
    return tuple(sum(x[t]*sigma[t][k] for t in range(g.r)) % g.mods[k] for k in range(g.r))
def compose(g, s1, s2):
    return [apply(g, s1, s2[i]) for i in range(g.r)]
def check_anti(g, sigma):
    for x in g.elem():
        if g.q(apply(g,sigma,x)) != (-g.q(x))%1: return False
    return True
def order_aut(g, sigma):
    ident=[tuple(1 if k==i else 0 for k in range(g.r)) for i in range(g.r)]
    cur=ident; o=0
    while True:
        cur=compose(g, sigma, cur); o+=1
        if cur==ident: return o

def aut_2group(mods, p=2):
    """enumerate Aut(A) for A = prod Z/mods[i] (all moduli powers of p)"""
    r=len(mods)
    # hom images: sigma(e_i) in A with order dividing mods[i] -> coordinates multiples of mods[k]/gcd
    from math import gcd
    cand=[]
    for i in range(r):
        ni=mods[i]
        ranges=[range(0, mods[k], mods[k]//gcd(mods[k],ni)) for k in range(r)]
        cand.append(list(itertools.product(*ranges)))
    def invertible(imgs):
        # check generated subgroup size
        from collections import deque
        S={tuple(0 for _ in range(r))}; dq=deque([tuple(0 for _ in range(r))])
        while dq:
            u=dq.popleft()
            for h in imgs:
                v=tuple((u[k]+h[k])%mods[k] for k in range(r))
                if v not in S: S.add(v); dq.append(v)
        size=1
        for m in mods: size*=m
        return len(S)==size
    res=[]
    def rec(i,chosen):
        if i==r:
            if invertible(chosen): res.append(tuple(chosen))
            return
        for x in cand[i]:
            rec(i+1, chosen+[x])
    rec(0,[])
    return res

def anti_orders(g):
    auts=aut_2group(g.mods)
    orders=[]
    for s in auts:
        if check_anti(g,s):
            orders.append(order_aut(g,s))
    from collections import Counter
    return Counter(orders), len(auts)

if __name__=="__main__":
    # A0, Q0
    gA0=MG.from_blocks([('C',3,1),('C',3,3)])
    qQ0=MG((4,4),(12,4),{(0,1):3})
    for name,g in [("A0",gA0),("Q0",qQ0)]:
        cnt,tot=anti_orders(g)
        print(name, g.mods, "|Aut|=%d"%tot, "anti-orders:", dict(cnt), "c=",g.gauss_c()[0])
    # A1
    gA1=MG((2,2,8,8),(1,3,4,28),{})
    tau=[(0,1,0,0),(1,0,0,0),(0,0,0,3),(0,0,3,0)]
    sig=[(0,1,0,0),(1,0,4,4),(1,0,2,1),(1,0,3,2)]
    print("A1 tau anti?",check_anti(gA1,tau),"order",order_aut(gA1,tau))
    print("A1 sigma anti?",check_anti(gA1,sig),"order",order_aut(gA1,sig))
    K1=(1,1,0,4)
    print("tau(K1)=",apply(gA1,tau,K1),"sigma(K1)=",apply(gA1,sig,K1),"sigma^2(K1)=",apply(gA1,compose(gA1,sig,sig),K1))
    # order 128 example B (+) C
    B=MG((4,2),(2,1),{(0,1):1})  # q=x^2/8+y^2/4+xy/2: a1/16=1/8 -> a1=2; a2/4=1/4 -> a2=1; c/2=1/2 -> c=1
    print("B:",B.mods,B.a,B.c,"nondeg",B.is_nondegenerate(),"c=",B.gauss_c()[0])
    # C = (Z8 x Z2, 3x^2/16 + y^2/4): a1=3*64/16=12; a2=1
    C=MG((8,2),(12,1),{})
    print("C:",C.mods,C.a,C.c,"nondeg",C.is_nondegenerate(),"c=",C.gauss_c()[0])
    for n in [1,2,3,4,8]:
        s,M=sum_roots(list(C.qvals().values()),n)
        print("  tau_%d(C) real=%s"%(n,cyc_is_real(s)))
    A=B.orthogonal(C)
    A=canonicalize(A)
    print("A=B+C:",A.mods,A.a,A.c,"nondeg",A.is_nondegenerate(),"c=",A.gauss_c()[0])
    vd=A.value_dist()
    print("A twist-real (vd symmetric)?", all(vd.get(v,0)==vd.get((-v)%1,0) for v in vd))
    # anti-isometry of B from paper: (x,y)->(x+2y mod4, x+y mod2)
    # represent as images of e1=(1,0)->(1,1), e2=(0,1)->(2,1)
    print("B anti-isometry check:", check_anti(B, [(1,1),(2,1)]))
    # check C has no anti-isometry (enumerate Aut(Z8 x Z2) small)
    cnt,tot=anti_orders(C)
    print("C |Aut|=%d anti-orders:"%tot, dict(cnt))
