from math import isqrt, gcd
from collections import defaultdict
from rank2_aut import reduce_indef, is_reduced_inf

def divisors(n):
    ds=[]
    i=1
    while i*i<=n:
        if n%i==0:
            ds.append(i)
            if i*i!=n: ds.append(n//i)
        i+=1
    return ds

def reduced_forms_of_D(D):
    out=set()
    # case b>0, ac<0, (a-c)^2<D
    bmax=isqrt(D-1) if D>0 else 0
    for b in range(1,bmax+1):
        if (D-b*b)%4!=0: continue
        N=(D-b*b)//4
        if N<=0: continue
        for a in divisors(N):
            for aa in (a,-a):
                cc=-N//aa
                if (aa-cc)*(aa-cc)<D:
                    out.add((aa,b,cc))
    # square D special cases a=0 or c=0
    d=isqrt(D)
    if d*d==D:
        b=d
        if b>0 and (D-b*b)%4==0:
            # a=0: -b<2c<=b
            for c in range(-b//2 + 1, b//2 + 1):
                if -b < 2*c <= b:
                    # b^2 -4*0*c = b^2 = D
                    out.add((0,b,c))
            # c=0: -b<2a<=b
            for a in range(-b//2 + 1, b//2 + 1):
                if -b < 2*a <= b:
                    out.add((a,b,0))
    return out

def cycle_key(f):
    # reduce form and iterate cycle, return canonical min tuple of forms in proper cycle
    D=f[1]*f[1]-4*f[0]*f[2]
    if isqrt(D)**2==D:
        # split: just reduce to canonical? Our reduce_indef may not handle square; use crude canonical sorted orbit via reduction? For comparison use Sage list
        return None
    r,U=reduce_indef(*f)
    from rank2_aut import rho_with_matrix
    cur=r; cyc=[]
    while cur not in cyc:
        cyc.append(cur)
        cur=rho_with_matrix(*cur)[0]
    return tuple(min(cyc))

if __name__=='__main__':
    import json
    sage_forms=json.load(open('forms_D600.json'))
    sage_by_D=defaultdict(set)
    for D,a,b,c in sage_forms: sage_by_D[D].add((a,b,c))
    total_cycles=0; mism=0
    for D in range(1,601):
        if D%4 not in (0,1): continue
        reds=reduced_forms_of_D(D)
        # for nonsquare, compute cycles
        if isqrt(D)**2!=D:
            keys={}
            for f in reds:
                k=cycle_key(f)
                keys.setdefault(k,[]).append(f)
            rep=set()
            for k,fs in keys.items():
                # choose a reduced form from Sage list in this cycle
                # find which sage form in fs (should be exactly one per cycle? Sage reps might not be reduced? they are)
                reps=[x for x in fs if x in sage_by_D[D]]
                if len(reps)!=1:
                    print('cycle issue D',D,'cycle',k,'reps',reps,'sage_intersection',sage_by_D[D]&set(fs)); mism+=1
                rep.add(reps[0] if reps else fs[0])
            if rep!=sage_by_D[D]:
                print('MISMATCH D',D,'brute',len(rep),'sage',len(sage_by_D[D]), 'extra',rep-sage_by_D[D], 'missing',sage_by_D[D]-rep); mism+=1
            total_cycles+=len(keys)
        else:
            # square D: compare just that every sage form reduced, and total count matches? Need classify square forms too; skip initially
            pass
    print('nonsquare mismatch',mism,'nonsquare cycles',total_cycles)
