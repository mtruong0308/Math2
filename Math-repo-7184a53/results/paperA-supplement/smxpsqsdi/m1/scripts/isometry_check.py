from fractions import Fraction
from collections import Counter
import itertools, math
from hermlib import discriminant_form
from verify_blocks import mat_type3, mat_type4, mat_type2, mat_type1
from fqm import C,E,F

def qfrac(qc):
    r,k=qc
    return Fraction(r,1<<k) if k>0 else Fraction(0)

def form_from_herm(A,B):
    res=discriminant_form(A,B)
    exps=res['exps']
    # note itertools.product order of hermlib uses exps as returned (SNF order)
    q=[qfrac(x) for x in res['q_table']]
    return exps,q

def block_form(exps_list):
    # direct sum of standard blocks; exps sorted? build matching product order
    exps=tuple(exps_list)
    qs=[Fraction(0)]
    # build in nested order matching itertools.product over exps
    # direct sum: iterate over tuple coordinates and sum block q
    blocks=[]
    # we only use explicit C/E/F known tables via recursion
    raise NotImplementedError

def Cq(r,t): return C(r,t)
def Eq(r): return E(r)
def Fq(r): return F(r)

def direct_q(blocks):
    # blocks list of (exps_tuple, q_table in product order)
    exps=tuple(e for ex,qt in blocks for e in ex)
    q=[]
    for y in itertools.product(*[range(1<<e) for e in exps]):
        idx=0; s=Fraction(0); pos=0
        for ex,qt in blocks:
            m=len(ex)
            sub=y[pos:pos+m]; pos+=m
            # index in qt
            idx=0
            for yi,e in zip(sub,ex):
                idx=idx*(1<<e)+yi
            s+=qt[idx]
        q.append(s-math.floor(s))
    return exps,q

def isometry_test(f1,f2):
    (ex1,q1)=f1; (ex2,q2)=f2
    assert sorted(ex1)==sorted(ex2), "group mismatch"
    # q tables indexed ints; need dict keyed tuple
    def tab(ex,q):
        d={}
        for i,y in enumerate(itertools.product(*[range(1<<e) for e in ex])):
            d[y]=q[i]
        return d
    t1=tab(ex1,q1); t2=tab(ex2,q2)
    # polar
    def polar(tab,ex,x,y):
        z=tuple((a+b)%(1<<e) for a,b,e in zip(x,y,ex))
        return tab[z]-tab[x]-tab[y]
    # source basis
    basis=[tuple(1 if j==i else 0 for j in range(len(ex1))) for i in range(len(ex1))]
    # candidate images for each basis vector in target with same order/relation; search
    N=len(ex1)
    # precompute elements of target
    elems=list(itertools.product(*[range(1<<e) for e in ex2]))
    # q on source basis and b on pairs
    qb=[t1[basis[i]] for i in range(N)]
    bb=[[polar(t1,ex1,basis[i],basis[j]) for j in range(N)] for i in range(N)]
    # order condition
    def order_div(y,ex,i):
        e=ex2[i]
        return all((yi*(1<<0)) is not None for yi in [0]) # placeholder
    # candidate must satisfy n_i y_i =0 for n_i=2^{e_i}? group exps align; we require map well-defined: 2^{ex1[i]} y_i =0 in target
    def annihilates(y,e):
        return all((yi*(1<<e))%(1<<ei)==0 for yi,ei in zip(y,ex2))
    cands=[]
    for i in range(N):
        ci=[]
        for y in elems:
            if t2[y]==qb[i] and annihilates(y,ex1[i]):
                ci.append(y)
        cands.append(ci)
    # backtracking
    sol=[None]*N
    used=set()
    def bt(i):
        if i==N:
            # check generates and all q values
            # compute map on all elements
            mp={}
            for y in itertools.product(*[range(1<<e) for e in ex1]):
                z=tuple(sum(y[k]*sol[k][j] for k in range(N))%(1<<ex2[j]) for j in range(N))
                if t2[z]!=t1[y]:
                    return False
            return True
        for y in cands[i]:
            ok=True
            for j in range(i):
                z=tuple((a+b)%(1<<e) for a,b,e in zip(sol[j],y,ex2))
                # polar from t2
                bval=t2[z]-t2[sol[j]]-t2[y]
                if bval!=bb[i][j]: ok=False; break
            if not ok: continue
            sol[i]=y
            if bt(i+1): return True
        return False
    return bt(0)

if __name__=="__main__":
    # Test type3 n=1,2 vs E_n E_{n+1}
    for n in [1,2]:
        A,B=mat_type3(n)
        f1=form_from_herm(A,B)
        # target direct sum of E_n and E_{n+1}: E(r) exps (r,r), tables E(r)
        f2=direct_q([((n,n),E(n)),((n+1,n+1),E(n+1))])
        # note exps order from hermlib may be sorted differently; isometry_test assumes same len; formula uses ex1 order.
        print("type3 n=",n,"exps source",f1[0],"target",f2[0],"isometric:",isometry_test(f1,f2) if sorted(f1[0])==sorted(f2[0]) else "exps differ")
    for n in [1,2]:
        A,B=mat_type4(n)
        f1=form_from_herm(A,B)
        f2=direct_q([((n,n),F(n)),((n+1,n+1),F(n+1))])
        print("type4 n=",n,"exps source",f1[0],"target",f2[0],"isometric:",isometry_test(f1,f2) if sorted(f1[0])==sorted(f2[0]) else "exps differ")
    for n in [1,2]:
        A,B=mat_type2(n)
        f1=form_from_herm(A,B)
        f2=direct_q([((n,n),E(n)),((n,n),E(n))])
        print("type2 n=",n,"exps source",f1[0],"target",f2[0],"isometric:",isometry_test(f1,f2) if sorted(f1[0])==sorted(f2[0]) else "exps differ")
