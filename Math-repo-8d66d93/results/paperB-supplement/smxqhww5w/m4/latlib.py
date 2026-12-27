from fractions import Fraction
import itertools, math
import sympy as sp
from sympy.matrices.normalforms import smith_normal_form

def mat(G):
    return sp.Matrix(G)

def inv_frac(G):
    return sp.Matrix(G).inv()

def dual_gram(G):
    return sp.Matrix(G).inv()

def discriminant_group(G):
    """Return SNF diag d_i and generators of L*/L as fractions in dual basis.
    L = Z^n with Gram G. L* = G^{-1} Z^n. A = L*/L = Z^n / G Z^n? 
    Identify x in L* with vector of pairings u = G x in Z^n? Let x = G^{-1} u, u in Z^n; x mod L <=> u mod G Z^n.
    So A_L = Z^n / G Z^n."""
    n=G.rows
    S=smith_normal_form(sp.Matrix(G), domain=sp.ZZ)
    # SNF gives D = U G V; invariant factors diag
    return S

def snf_with_transforms(G):
    # sympy smith_normal_form doesn't return transforms easily; implement or use sympy's smith_normal_decomp?
    pass

def hermite_normal_form(A):
    # column-style HNF for integer matrix using sympy
    return sp.Matrix(A).hermite_normal_form()

def get_snf(G):
    # compute SNF and transformation matrices via sympy smith_normal_decomp if available
    try:
        D,U,V = sp.matrices.normalforms.smith_normal_decomp(G, domain=sp.ZZ)
        return D,U,V
    except Exception as e:
        print("no decomp",e)
        raise

def discr_q(G):
    """Compute A_L = Z^n/G Z^n, q(x)=x^T G^{-1} x /2 mod 1, where x=G^{-1}u? 
    Wait standard: element x = G^{-1} u (u in Z^n) represents class u mod G Z^n.
    Then x^2 = u^T G^{-1} u, q(x) = x^2/2 mod 1.
    Return (list of group elements as tuples mod invariant factors, q values, b values)."""
    n=G.rows
    D,U,V=get_snf(sp.Matrix(G))
    # D = U G V; so G = U^{-1} D V^{-1}; G Z^n = U^{-1} D Z^n (since V unimodular cols)
    # u mod G Z^n: transform w = U u mod D Z^n
    d=[int(D[i,i]) for i in range(n)]
    Ginv=sp.Matrix(G).inv()
    # enumerate group elements w in prod Z/d_i, corresponding u = U^{-1} w
    Uinv=U.inv()
    elems=[]
    for w in itertools.product(*[range(di) for di in d]):
        u=Uinv*sp.Matrix(w)
        u=[sp.Integer(x) for x in u]
        # x^2 = u^T G^{-1} u
        x2=sum(u[i]*Ginv[i,j]*u[j] for i in range(n) for j in range(n))
        q=(sp.Rational(x2)/2) % 1
        elems.append((w,u,sp.Rational(q)))
    return d, elems

def q_add(w1,w2,d):
    return tuple((a+b)%di for a,b,di in zip(w1,w2,d))

def aut_discr(d, elems):
    n=len(d)
    idx=[i for i in range(n) if d[i]>1]
    q={w:qv for (w,u,qv) in elems}
    allelem=[w for (w,u,qv) in elems]
    def order_divides(y,di):
        return all((di*y[j])%d[j]==0 for j in range(n))
    def b(x,y): return q[q_add(x,y,d)]-q[x]-q[y]
    candidates=[[y for y in allelem if order_divides(y,d[i])] for i in idx]
    auts=[]
    for imgs in itertools.product(*candidates):
        ok=True
        for i,y in zip(idx,imgs):
            ei=tuple(1 if k==i else 0 for k in range(n))
            if q[y]!=q[ei]: ok=False;break
        if not ok: continue
        for a in range(len(idx)):
            for c in range(a+1,len(idx)):
                i,j=idx[a],idx[c]
                ei=tuple(1 if k==i else 0 for k in range(n))
                ej=tuple(1 if k==j else 0 for k in range(n))
                if b(imgs[a],imgs[c])!=b(ei,ej): ok=False;break
            if not ok: break
        if not ok: continue
        # bijective
        gen=set([tuple(0 for _ in range(n))])
        changed=True
        while changed:
            changed=False
            for g in list(gen):
                for y in imgs:
                    z=q_add(g,y,d)
                    if z not in gen:
                        gen.add(z); changed=True
        if len(gen)==math.prod(d): auts.append(dict(zip(idx,imgs)))
    return auts,q

if __name__=="__main__":
    # test A_1: Gram [2]
    for name,G in [("A1",[[2]]),("A1^2",[[2,0],[0,2]]),("U(2)",[[0,2],[2,0]]),("D4",[[2,-1,0,0],[-1,2,-1,-1],[0,-1,2,0],[0,-1,0,2]])]:
        G=sp.Matrix(G)
        d,elems=discr_q(G)
        auts,q=aut_discr(d,elems)
        print(name,d,"|A|",math.prod(d),"|Aut|",len(auts))
        for (w,u,qv) in elems: print("  ",w,u,qv)
