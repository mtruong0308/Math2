from fractions import Fraction
from collections import Counter

def isotropic_subgroups_general(Q, m):
    """Return list of frozensets of indices, all totally isotropic subgroups of order m (assuming m in 1..8,12 maybe)."""
    if m == 1:
        return [frozenset([0])]
    add=Q.add; q=Q.q; b=Q.b; order=Q.order; N=Q.N
    res=set()
    def closure(gens):
        S={0}
        frontier=[0]
        while frontier:
            x=frontier.pop()
            for g in gens:
                y=add[x][g]
                if y not in S:
                    S.add(y); frontier.append(y)
        return frozenset(S)
    def is_iso(H):
        return all(q[h]==0 for h in H) and all(add[x][y] in H for x in H for y in H)
    if m in (2,3,5,7,11,13):
        for x in range(1,N):
            if order[x]==m and q[x]==0:
                H=closure([x])
                assert len(H)==m
                if is_iso(H): res.add(H)
    elif m == 4:
        for x in range(1,N):
            if order[x]==4 and q[x]==0:
                H=closure([x]); assert len(H)==4
                if is_iso(H): res.add(H)
        ord2=[x for x in range(1,N) if order[x]==2 and q[x]==0]
        for ii in range(len(ord2)):
            x=ord2[ii]
            for jj in range(ii+1,len(ord2)):
                y=ord2[jj]
                if add[x][y]==x or add[x][y]==y or add[x][y]==0: continue
                H=closure([x,y])
                if len(H)==4 and is_iso(H): res.add(H)
    elif m in (6,12):
        # split primes 2 and 3: enumerate order-2 isotropic x, order-3 isotropic y orthogonal
        ord2=[x for x in range(1,N) if order[x]==2 and q[x]==0]
        ord3=[y for y in range(1,N) if order[y]==3 and q[y]==0]
        for x in ord2:
            for y in ord3:
                if b[x][y]==0:
                    H=closure([x,y])
                    if len(H)==2*3 and is_iso(H): res.add(H)
        if m==12:
            # 4-part order4 and 3-part order3: need all order4 isotropic subgroups of 2-primary part times 3-primary
            # generate order4 subgroup candidates (cyclic or V4) and order3 y orthogonal
            subs4=[]
            for x in range(1,N):
                if order[x]==4 and q[x]==0:
                    H=closure([x])
                    if is_iso(H): subs4.append(H)
            ord2=[x for x in range(1,N) if order[x]==2 and q[x]==0]
            for ii in range(len(ord2)):
                x=ord2[ii]
                for jj in range(ii+1,len(ord2)):
                    y=ord2[jj]
                    z=add[x][y]
                    if z in (0,x,y): continue
                    H=closure([x,y])
                    if len(H)==4 and is_iso(H): subs4.append(H)
            subs4=list(set(subs4))
            for H4 in subs4:
                for y in ord3:
                    if all(b[h][y]==0 for h in H4):
                        H=closure(list(H4)+[y])
                        if len(H)==12 and is_iso(H): res.add(H)
    elif m == 8:
        # C8 cyclic
        for x in range(1,N):
            if order[x]==8 and q[x]==0:
                H=closure([x]); assert len(H)==8
                if is_iso(H): res.add(H)
        # C4 x C2
        ord4=[x for x in range(1,N) if order[x]==4 and q[x]==0]
        ord2=[x for x in range(1,N) if order[x]==2 and q[x]==0]
        for x in ord4:
            Hx=closure([x]); assert len(Hx)==4
            for y in ord2:
                if y in Hx: continue
                if b[x][y]==0 and b[add[x][x]][y]==0:
                    H=closure([x,y])
                    if len(H)==8 and is_iso(H): res.add(H)
        # C2^3
        # recursive build independent isotropic order2 elements orthogonal
        iso2=ord2
        # for each x, build pairs y,z
        for ii in range(len(iso2)):
            x=iso2[ii]
            # candidates y > x index, orthogonal to x
            cand=[y for y in iso2[ii+1:] if b[x][y]==0 and add[x][y] not in (0,x,y)]
            for jj in range(len(cand)):
                y=cand[jj]
                xy=add[x][y]
                Hxy=closure([x,y])
                for z in cand[jj+1:]:
                    if b[x][z]!=0 or b[y][z]!=0: continue
                    H=closure([x,y,z])
                    if len(H)==8 and is_iso(H): res.add(H)
    else:
        raise ValueError("unsupported m=%s"%m)
    return sorted(res, key=lambda H: tuple(sorted(H)))
