"""Exact c and s_min for Wall-Durfee block families.

For a single block, L=1 for C/O and L=2 for E/F, c is computed by exact
Gauss sum, and Nikulin's equality conditions are evaluated directly from the
block's K_p unit class (C_r(t)->t, E_r->-1=7, F_r->3).  No large 2-group
Wall-Durfee cache is needed.
"""
import sys, json
sys.path.insert(0,'scripts')
from collections import Counter
from metric import MG
from math import gcd

def legendre(a,p):
    a%=p
    if a==0: return 0
    return 1 if pow(a,(p-1)//2,p)==1 else -1

def block_smin(kind,r=None,t=None,p=None,k=None,u=None):
    if kind=='C':
        g=MG.from_blocks([('C',r,t)])
        c=g.gauss_c()[0]%8; L=1
        # r0 smallest >=1 congruent c mod8
        r0=c if c>=1 else 8
        ok=True
        if r0==1: # equality L=1
            if r==1: pass # has C1 summand -> condition vacuous
            else:
                # 2-adic: Aodd=1, U2=t mod8; require 1 = +-t mod8
                ok = (1%8==t%8) or (1%8==(-t)%8)
        return (r0 if ok else r0+8), c, L
    if kind in ('E','F'):
        bl=('E',r) if kind=='E' else ('F',r)
        g=MG.from_blocks([bl]); c=g.gauss_c()[0]%8; L=2
        # r0 smallest >=2 congruent c mod8
        r0=c
        while r0<2: r0+=8
        ok=True
        if r0==2: # equality
            U=7 if kind=='E' else 3
            ok=(1%8==U%8) or (1%8==(-U)%8)
        return (r0 if ok else r0+8), c, L
    if kind=='O':
        g=MG.from_blocks([('U',p,k,u)]); c=g.gauss_c()[0]%8; L=1
        r0=c if c>=1 else 8
        # c even for odd p, so r0 != 1; no equality condition triggered
        return r0,c,L

if __name__=='__main__':
    out={}
    rows=[]
    for r in range(1,9):
        for t in (1,3,5,7):
            s,c,L=block_smin('C',r=r,t=t)
            rows.append({'block':'C_%d(%d)'%(r,t),'r':r,'t':t,'c':c,'L':L,'smin':s})
    out['C']=rows
    rows=[]
    for r in range(1,5):
        for kind in ('E','F'):
            s,c,L=block_smin(kind,r=r)
            rows.append({'block':'%s_%d'%(kind,r),'kind':kind,'r':r,'c':c,'L':L,'smin':s})
    out['EF']=rows
    rows=[]
    maxp=125
    primes=[n for n in range(3,maxp+1) if all(n%d for d in range(2,int(n**0.5)+1))]
    for p in primes:
        pk=p; k=0
        while pk<=maxp:
            k+=1
            reps=[(1,1)]
            for a in range(2,p):
                if legendre(a,p)==-1:
                    reps.append((a,-1)); break
            for u,eps in reps:
                s,c,L=block_smin('O',p=p,k=k,u=u)
                rows.append({'block':'O(%d,%d,%d)'%(p,k,u),'p':p,'k':k,'u':u,'eps':eps,'c':c,'L':L,'smin':s})
            pk*=p
    out['O']=rows
    json.dump(out,open('work/block_table.json','w'),indent=1)
    print('C table:')
    for r in range(1,9):
        print(' r=%d'%r, {t:[x['smin'] for x in out['C'] if x['r']==r and x['t']==t][0] for t in (1,3,5,7)})
    print('EF table:')
    for x in out['EF']: print(' ',x)
    print('O counts:',Counter(x['smin'] for x in out['O']),'rows',len(out['O']))
    # verify formulas against general nikulin formula for those with order<=32 (cached safe)
    print('done')
