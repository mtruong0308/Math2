from fqm import *
from fractions import Fraction
from math import gcd
from itertools import product

def all_bilinear_forms(mods):
    r=len(mods)
    # entries c_ij mod gcd(n_i,n_j) for i<=j
    pairs=[(i,j) for i in range(r) for j in range(i,r)]
    ranges=[range(gcd(mods[i],mods[j])) for (i,j) in pairs]
    for vals in product(*ranges):
        Q=[[Fraction(0) for _ in range(r)] for _ in range(r)]
        for (i,j),c in zip(pairs,vals):
            g=gcd(mods[i],mods[j])
            Q[i][j]=Fraction(c,g); Q[j][i]=Fraction(c,g)
        F=Form(mods,Q,kind='bil')
        if F.is_nondegenerate():
            yield F

def all_quadratic_forms(mods):
    # Q_ii = c_i/n_i with c_i*n_i even ; Q_ij = c_ij/gcd
    r=len(mods)
    pairs=[(i,j) for i in range(r) for j in range(r) if i<j]
    diag_ranges=[]
    for n in mods:
        diag_ranges.append([c for c in range(2*n) if (c*n)%2==0])
    off_ranges=[range(gcd(mods[i],mods[j])) for (i,j) in pairs]
    for dvals in product(*diag_ranges):
        for ovals in product(*off_ranges):
            Q=[[Fraction(0) for _ in range(r)] for _ in range(r)]
            for i,n in enumerate(mods):
                Q[i][i]=Fraction(dvals[i], n)
            for (i,j),c in zip(pairs,ovals):
                g=gcd(mods[i],mods[j])
                Q[i][j]=Fraction(c,g); Q[j][i]=Fraction(c,g)
            F=Form(mods,Q,kind='quad')
            if F.is_nondegenerate():
                yield F

def classify(Flist, kind):
    # group by mods already; orbit under Aut
    if not Flist: return []
    mods=Flist[0].mods
    auts=aut_group(mods)
    reps=[]
    for F in Flist:
        found=False
        for R in reps:
            if is_isometric_quad(F,R,auts=auts):
                found=True; break
        if not found:
            reps.append(F)
    return reps

if __name__=='__main__':
    groups16 = [(2,2,4),(4,4),(2,8),(16,)]
    groups8 = [(2,2,2),(2,4),(8,)]
    for mods in groups8+groups16:
        bl=list(all_bilinear_forms(mods))
        ql=list(all_quadratic_forms(mods))
        print('mods',mods,'bilinear forms',len(bl),'quad forms',len(ql))
        auts=aut_group(mods)
        print(' |Aut|',len(auts))
        breps=[]; 
        for F in bl:
            if not any(is_isometric_quad(F,R,auts=auts) for R in breps):
                breps.append(F)
        qreps=[]
        for F in ql:
            if not any(is_isometric_quad(F,R,auts=auts) for R in qreps):
                qreps.append(F)
        print(' bil classes',len(breps),' quad classes',len(qreps))
        # value distributions / c
        print('  bil reps:', [ ''.join(str(x) for x in R) for R in [] ])
        for R in qreps:
            print('   quad', R.mods, [[str(x) for x in row] for row in R.Q], 'c=',c_gauss(R), 'dist', R.value_distribution())
