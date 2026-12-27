import itertools

# V = F_2^k represented as tuples of bits; q values in Z/4 (0,1,2,3) representing /4 mod 1.
def add(x,y): return tuple((a+b)%2 for a,b in zip(x,y))
def negq(v): return (-v)%4
def qadd(a,b): return (a+b)%4

def is_valid(k, q):
    V=list(itertools.product([0,1], repeat=k))
    assert q[tuple([0]*k)]==0
    # polarization b(x,y) in Z/2 encoded 0 or 2 (i.e. 0 or 1/2 -> 2/4)
    b={}
    for x in V:
        for y in V:
            val=(q[add(x,y)]-q[x]-q[y])%4
            if val not in (0,2): return None
            b[(x,y)]=val//2
    # bilinear check and nondegenerate
    for x in V:
        for y in V:
            for z in V:
                if b[(add(x,y),z)] != (b[(x,z)]+b[(y,z)])%2: return None
        # b(x,x) = 2q(x) mod 4? 2*q(x) mod 4 should equal b(x,x)*2 mod 4
        if (2*q[x])%4 != (2*b[(x,x)])%4: return None
    # nondegenerate: kernel zero
    for x in V:
        if x!=tuple([0]*k) and all(b[(x,y)]==0 for y in V): return None
    return b

def aut_group(k,q):
    V=list(itertools.product([0,1], repeat=k))
    # linear maps given by images of basis
    basis=[tuple(1 if i==j else 0 for j in range(k)) for i in range(k)]
    auts=[]
    # enumerate all invertible linear maps via images of basis (k^k possibilities 8^3=512)
    for imgs in itertools.product(V, repeat=k):
        # build matrix columns
        # check linear independence
        M=imgs
        # check q(Mx)=q(x) for all x
        ok=True
        for x in V:
            y=tuple(sum(x[i]*imgs[i][j] for i in range(k))%2 for j in range(k))
            if q[y]!=q[x]: ok=False;break
        if ok:
            # check invertible
            seen=set()
            for x in V:
                y=tuple(sum(x[i]*imgs[i][j] for i in range(k))%2 for j in range(k))
                seen.add(y)
            if len(seen)==2**k:
                auts.append(imgs)
    return auts

for k in [1,2,3]:
    V=list(itertools.product([0,1], repeat=k))
    # enumerate q: assign values on basis? brute force q on all nonzero? 4^(2^k-1) for k=3 huge (4^7=16384 fine)
    basis_vectors=V[1:]
    forms={}
    for vals in itertools.product(range(4), repeat=len(V)-1):
        q={V[0]:0}
        for v,val in zip(basis_vectors, vals):
            q[v]=val
        b=is_valid(k,q)
        if b is not None:
            auts=aut_group(k,q)
            # classify up to GL action: canonical signature via orbit of q under GL(k,2)
            forms.setdefault(len(auts), []).append((q,len(auts)))
    print("k=",k, {order:len(lst) for order,lst in forms.items()})
