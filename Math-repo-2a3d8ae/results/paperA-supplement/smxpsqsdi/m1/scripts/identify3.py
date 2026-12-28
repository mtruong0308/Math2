from fractions import Fraction
from collections import Counter
import itertools, math, re
from fqm import C,E,F,gauss_beta
from hermlib import discriminant_form
from compute_blocks import Amat, Hmat

def sum_qs(qs):
    out=[Fraction(0)]
    for q in qs:
        out=[ (a+b)-math.floor(a+b) for a in out for b in q]
    return out

def elem_order(y,exps):
    best=0
    for yi,ei in zip(y,exps):
        if yi==0: v=0
        else:
            v=0
            yy=yi
            while yy%2==0: yy//=2; v+=1
            v=ei-v
        best=max(best,v)
    return 1<<best

def oq_from_q(exps,q):
    cnt=Counter()
    for idx,y in enumerate(itertools.product(*[range(1<<e) for e in exps])):
        cnt[(elem_order(y,exps), q[idx])] += 1
    return cnt

def blocks_all(r):
    # all C_r(t) and E_r,F_r? We'll build combinations of blocks with given exps
    pass

# generate blocks up to order 16
blocklist=[]
for r in [1,2,3]:
    ts=[1,3] if r==1 else [1,3,5,7]
    for t in ts:
        blocklist.append((f"C_{r}({t})", C(r,t), (r,)))
for r in [1,2,3]:
    blocklist.append((f"E_{r}", E(r), (r,r)))
    blocklist.append((f"F_{r}", F(r), (r,r)))

def search(target_oq, target_beta, target_exps, max_blocks=6):
    target_exps=tuple(sorted(target_exps))
    target_order=1
    for e in target_exps: target_order*=1<<e
    hits=[]
    def rec(start, names, qs, exps, order):
        if order>target_order: return
        if order==target_order and tuple(sorted(exps))==target_exps:
            q=sum_qs(qs)
            if oq_from_q(exps_sorted, q)==target_oq and gauss_beta(q)==target_beta:
                hits.append(" + ".join(names))
            return
        if len(names)>=max_blocks: return
        for i in range(start,len(blocklist)):
            name,q,ex=blocklist[i]
            no=order*len(q)
            if no>target_order: continue
            rec(i,names+[name],qs+[q],exps+list(ex),no)
    # careful: oq_from_q needs exps in the order used by sum_qs, which is order of concatenation of exps
    # we'll instead compute oq by combining block oq distributions (since order of element in product is lcm)
    def oq_combine(list_oq):
        cur=Counter({(1,Fraction(0)):1})
        for oq in list_oq:
            new=Counter()
            for (o1,q1),c1 in cur.items():
                for (o2,q2),c2 in oq.items():
                    q=(q1+q2)-math.floor(q1+q2)
                    new[(math.lcm(o1,o2),q)] += c1*c2
            cur=new
        return cur
    def rec2(start,names,oqs,exps,order):
        if order>target_order: return
        if order==target_order and tuple(sorted(exps))==target_exps:
            oq=oq_combine(oqs)
            # beta from sum of block betas
            beta=0
            # compute from q table later
            if oq==target_oq:
                hits.append((oq,names))
            return
        if len(names)>=max_blocks: return
        for i in range(start,len(blocklist)):
            name,q,ex=blocklist[i]
            no=order*len(q)
            if no>target_order: continue
            oq=oq_from_q(ex,q)
            rec2(i,names+[name],oqs+[oq],exps+list(ex),no)
    rec2(0,[],[],[],1)
    # filter beta by constructing q for hits? We'll return hits names only
    return [names for oq,names in hits]

def analyze(label, AB, exps):
    res=discriminant_form(*AB)
    target=Counter()
    for (o,(r,k)),c in res['oq_counts'].items():
        target[(o, Fraction(r, 1<<k) if k>0 else Fraction(0))] += c
    print("===",label,"order",res['order'],"exps",sorted(res['exps']),"beta",res['beta'])
    print(" target oq:", sorted(((o,str(q)),c) for (o,q),c in target.items()))
    # hits without beta (target oq already implies same tau? since tau depends only q dist)
    hits=search(target,res['beta'],exps)
    print(" hits:", hits)

analyze("H(1)", Hmat(1), [1,1,2,2])
analyze("A(1)", Amat(1), [1,1,2,2])
analyze("H(2)", Hmat(2), [2,2,2,2])
analyze("A(2)", Amat(2), [2,2,2,2])
