import itertools, math

def add(x,y): return tuple((a+b)%2 for a,b in zip(x,y))

def build_q(k, qbas, bbas):
    # qbas list of q(e_i) in Z/4; bbas dict (i,j)->0/1 (representing 0 or 1/2)
    V=list(itertools.product([0,1], repeat=k))
    q={}
    for x in V:
        val=sum(x[i]*qbas[i] for i in range(k))
        val+=sum(x[i]*x[j]*(2*bbas[(i,j)]) for i in range(k) for j in range(i+1,k))
        q[x]=val%4
    return q

def valid(k,q):
    V=list(itertools.product([0,1], repeat=k))
    b={}
    for x in V:
        for y in V:
            val=(q[add(x,y)]-q[x]-q[y])%4
            if val not in (0,2): return None
            b[(x,y)]=val//2
    # bilinear
    for x in V:
        for y in V:
            for z in V:
                if b[(add(x,y),z)]!=(b[(x,z)]+b[(y,z)])%2: return None
        if (2*q[x])%4 != (2*b[(x,x)])%4: return None
    # nondegenerate
    for x in V:
        if x!=tuple([0]*k) and all(b[(x,y)]==0 for y in V): return None
    return b

def aut_group(k,q):
    V=list(itertools.product([0,1], repeat=k))
    # enumerate GL(k,2) matrices: k! * 2^{k(k-1)/2}? for k=4: 20160; for k=5: 9,999,360 too many
    auts=[]
    # generate all invertible matrices via tuples of independent columns
    for cols in itertools.product(V, repeat=k):
        # quick check independence
        if len(set(cols))<k: continue
        # build matrix with columns cols
        M=cols
        # rank check
        # compute images
        images={}
        for x in V:
            y=tuple(sum(x[i]*M[i][j] for i in range(k))%2 for j in range(k))
            images[x]=y
        if len(set(images.values()))<2**k: continue
        if all(q[images[x]]==q[x] for x in V):
            auts.append(M)
    return auts

for k in [4]:
    V=list(itertools.product([0,1], repeat=k))
    count={}
    seen_orbits=set()
    for qbas in itertools.product(range(4), repeat=k):
        for off in itertools.product([0,1], repeat=k*(k-1)//2):
            bbas={}
            idx=0
            for i in range(k):
                for j in range(i+1,k):
                    bbas[(i,j)]=off[idx]; idx+=1
            q=build_q(k,qbas,bbas)
            # valid check using b directly: b(e_i,e_i)=2qbas[i] mod4 must be 0 or 2, ok by qbas? 2qbas mod4 in {0,2} always
            b=valid(k,q)
            if b is None: continue
            # canonical representative of orbit: min tuple of q values over GL? expensive; just count Aut orders
            # to avoid counting forms multiple times, canonicalize q tuple under GL(k,2)
            key=tuple(q[x] for x in V)
            if key in seen_orbits: continue
            auts=aut_group(k,q)
            # mark orbit
            for M in itertools.product(V, repeat=k):
                # all linear maps (not necessarily invertible)
                img=[]
                for x in V:
                    y=tuple(sum(x[i]*M[i][j] for i in range(k))%2 for j in range(k))
                    img.append(q[y])
                if len(set(tuple(sum(x[i]*M[i][j] for i in range(k))%2 for j in range(k)) for x in V))<2**k:
                    continue
                # image form q' with q'(y)=q(M^{-1} y) not directly; skip canonicalization by using Aut count only on first seen
            count[len(auts)]=count.get(len(auts),0)+1
            # store a representative
            print("k",k,"qbas",qbas,"off",off,"|Aut|",len(auts))
    print("SUMMARY",count)
