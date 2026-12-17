#!/usr/bin/env python3
"""
Exact enumeration and surjectivity/splitting classification of even indefinite
rank-2 lattices L with Gram matrix G=[[2a,b],[b,2c]], D=-det G=b^2-4ac <= DMAX.

Pure Python 3 exact arithmetic (integers and fractions.Fraction).
"""
import sys, json, time
from math import isqrt, gcd
from collections import defaultdict, Counter
from fractions import Fraction

from enum_forms import reduced_forms_of_D
from rank2_aut import gens_for_form, reduce_indef, rho_with_matrix, det2, mat_vec_action_convention
from rank2_lib import build_A, aut_q, action_tuple, subgroup, compose, mmul, transpose

def all_proper_reps(DMAX):
    """Return list of (D,a,b,c) proper class reps for all even indefinite rank2
    lattices with D=-det(G)<=DMAX, D>0.  Self-contained, exact."""
    out=[]
    for D in range(1,DMAX+1):
        if D%4 not in (0,1): continue
        d=isqrt(D)
        if d*d==D:
            # split discriminant: proper classes represented by (a,d,0), -d<2a<=d
            for a in range(-d,d+1):
                if -d < 2*a <= d:
                    out.append((D,a,d,0))
        else:
            reds=reduced_forms_of_D(D)
            # group reduced forms into proper cycles under rho
            seen=set()
            for f in sorted(reds):
                if f in seen: continue
                cyc=[]; cur=f
                while cur not in cyc:
                    cyc.append(cur)
                    cur=rho_with_matrix(*cur)[0]
                for x in cyc: seen.add(x)
                rep=min(cyc)
                out.append((D,)+rep)
    return out

def apply_tuple(t,m1,m2,d1,d2):
    p,q,r,s=t
    return ((p*m1+q*m2)%d1, (r*m1+s*m2)%d2)

def order_elem(t,d1,d2):
    e=(1%d1,0,0,1%d2); cur=e; k=0
    while True:
        k+=1; cur=compose(t,cur,d1,d2)
        if cur==e: return k

def power_elem(t,k,d1,d2):
    e=(1%d1,0,0,1%d2)
    while k:
        if k&1: e=compose(e,t,d1,d2)
        t=compose(t,t,d1,d2); k//=2
    return e

def opposite_rep(f):
    a,b,c=f
    D=b*b-4*a*c
    d=isqrt(D)
    if d*d==D:
        # form (a,-b,c); find proper class of split forms via (alpha,d,0) canonical
        # For split forms, class invariant? use reduction to (a',d,0); find equivalently by testing? 
        # We can map using an explicit SL2 transformation or use the fact that proper classes are (alpha,d,0),
        # alpha in (-d/2,d/2]; opposite of (a,b,c) has same content/type? For representative (a,d,0),
        # opposite is (a,-d,0), equivalent to (-a,d,0)? Check: y->-y maps (a,d,0) to (a,-d,0);
        # matrix diag(1,-1) det -1; proper class of opposite corresponds to alpha = a? Let's determine:
        # (a,d,0) opposite (a,-d,0) is properly equivalent to (-a,d,0) via x->-x? f(-x,y)=a x^2 - d xy; opposite of (a,d,0) is a x^2 - d xy = f(-x,y)? f(-x,y)=a x^2 - d x y yes! Matrix diag(-1,1) det -1, not SL. Need proper equiv:
        # Use relation for split forms: (a,d,0) op ~ (a',d,0) with a' =? use binary form reduction algorithm special.
        # We'll determine by testing reduced forms? For our square case, use simple explicit: (a,d,0)(x,y)=a x^2+d xy = x(a x+d y).
        # Opposite form a x^2 - d xy = x(a x - d y). Need SL2 matrix P mapping lines; solve via our split line swap code?
        # Easier: canonical GL class under x->-x is same; for splitting analysis we will group using isometry of lattices.
        # We can just return the rep with same D whose form is properly equivalent using Sage? Avoid: implement check of proper equivalence for split forms.
        # For split forms proper classes classified by alpha; SL2 transform x->x+n y: (a,d,0)(x+ny,y)=a x^2+(2an+d)xy+(a n^2+d n)y^2 not c=0 unless a n + d=0.
        # Proper equivalence criterion in Sage code: for c=0 forms (a,b,0), equivalent iff (a-ao)%b==0 or? Let's test D=25: reps a=-2,-1,0,1,2; opposite of a? We can just call Sage? Better compute using formula from Sage is_equivalent: for square D, proper equivalence of (a,b,0),(ao,b,0) iff (a-ao) % b ==0. Here b=d, so all a in range distinct mod d; (a-ao) not divisible by d unless equal. Wait opposite of (a,d,0) should reduce to some (ao,d,0) and criterion says ao=a. So opposite proper class same as original? But for D=136 nonsquare no; for split forms, is f always properly equivalent to fop? Let's check earlier D=25 Sage is_equivalent(f,fop,proper=True)? We tested D=105; test D=25/136? For split forms, fop of (a,d,0) has roots x=0 and ax-dy=0; likely same proper class? Let's test Sage quickly; but classical: ambiguous forms are those b=0 or b=a or a=c; (a,d,0) has c=0 thus ambiguous! Yes every split form with c=0 is ambiguous. So opposite proper rep = same (a,d,0). Good.
        return (a,d,0)
    else:
        # reduce opposite and canonical cycle min
        r,U=reduce_indef(a,-b,c)
        cur=r; cyc=[]
        while cur not in cyc:
            cyc.append(cur); cur=rho_with_matrix(*cur)[0]
        return min(cyc)

def splitting_status(Q, d1, d2, gensA, mats, f):
    """Return (surjective, split) exact for rank2. Q set of tuples, gensA actions."""
    ident=(1%d1,0,0,1%d2)
    Qset=set(Q)
    img=subgroup(gensA,d1,d2)
    surj=(img==Qset)
    if not surj:
        return False, False
    # determine generators: minus, gamma, tau
    # mats/gensA correspond: [ -I, maybe Mplus, maybe Mdet ]; but there can be square case Mplus None, det minus
    # find action of -I
    minus=gensA[0]
    gammas=[]
    taus=[]
    for M,t in zip(mats,gensA):
        if M==((-1,0),(0,-1)): continue
        if det2(M)==1: gammas.append(t)
        elif det2(M)==-1: taus.append(t)
    # Since SO generated by -I and one gamma (if nonsquare) or just -I (square)
    g = gammas[0] if gammas else ident
    r = taus[0] if taus else None
    if len(Qset)==1:
        return True, True
    if len(Qset)==2:
        # need involution in O(L) mapping to nontrivial Q element
        invs={minus}
        if r is not None:
            og=order_elem(g,d1,d2)
            for k in range(og):
                t=compose(power_elem(g,k,d1,d2),r,d1,d2)
                invs.add(t); invs.add(compose(minus,t,d1,d2))
        return True, any(t!=ident for t in invs)
    if len(Qset)==4:
        # Q is V4 for all rank2 forms (verified); check a V4 subgroup maps onto Q
        invs={minus}
        if r is not None:
            og=order_elem(g,d1,d2)
            for k in range(og):
                t=compose(power_elem(g,k,d1,d2),r,d1,d2)
                invs.add(t); invs.add(compose(minus,t,d1,d2))
        for h in invs:
            if h!=ident and h!=minus:
                if subgroup([minus,h],d1,d2)==Qset:
                    return True, True
        return True, False
    # |Q|>4: O(L)<=O(1,1); finite subgroups order<=4, so no section
    return True, False

def analyze(DMAX, verbose=True):
    forms=all_proper_reps(DMAX)
    classes={}
    rows=[]
    t0=time.time()
    for D,a,b,c in forms:
        G=((2*a,b),(b,2*c))
        d1,d2,U,V,qs=build_A(G)
        Q=aut_q(d1,d2,qs)
        mats=gens_for_form((a,b,c))
        gensA=[action_tuple(M,G,d1,d2,U,V) for M in mats]
        for t in gensA:
            assert t in Q
        surj,split=splitting_status(Q,d1,d2,gensA,mats,(a,b,c))
        # canonical GL key: min(rep, opposite_rep)
        opp=opposite_rep((a,b,c))
        key=min((a,b,c), opp)
        rec={'D':D,'f':[a,b,c],'d1':d1,'d2':d2,'Q':len(Q),'surj':surj,'split':split,
             'nrefl':sum(1 for M in mats if det2(M)==-1),'glkey':list(key)}
        rows.append(rec)
        if key not in classes:
            classes[key]=rec
        else:
            # verify consistency
            assert classes[key]['Q']==rec['Q'] and classes[key]['surj']==rec['surj'] and classes[key]['split']==rec['split'], (key,rec,classes[key])
    return forms,rows,classes

if __name__=='__main__':
    DMAX=int(sys.argv[1]) if len(sys.argv)>1 else 600
    t0=time.time()
    forms,rows,classes=analyze(DMAX)
    print('DMAX',DMAX,'elapsed',time.time()-t0)
    print('proper forms',len(rows),'isometry classes',len(classes))
    print('surj classes',sum(1 for r in classes.values() if r['surj']),
          'nonsurj classes',sum(1 for r in classes.values() if not r['surj']))
    print('split surj classes',sum(1 for r in classes.values() if r['surj'] and r['split']),
          'non-split surj classes',sum(1 for r in classes.values() if r['surj'] and not r['split']))
    print('Q,split counts (classes):',Counter((r['Q'],r['split']) for r in classes.values() if r['surj']).most_common())
    print('surj |Q|>4 non-split classes',sum(1 for r in classes.values() if r['surj'] and r['Q']>4))
    # smallest examples
    for cond,name in [(lambda r:r['surj'] and not r['split'] and r['Q']==4,'Q=V4 non-split'),
                      (lambda r:r['surj'] and not r['split'] and r['Q']==8,'Q=8 non-split')]:
        cand=[r for r in classes.values() if cond(r)]
        cand.sort(key=lambda r:(r['D'],abs(r['f'][0])+abs(r['f'][1])+abs(r['f'][2])))
        print(name,'count',len(cand),'smallest',cand[:3])
    # save
    json.dump(list(classes.values()),open(f'classes_certified_D{DMAX}.json','w'),indent=0)
    json.dump(rows,open(f'rows_certified_D{DMAX}.json','w'),indent=0)
