import itertools

def all_GL(k):
    V=list(itertools.product([0,1], repeat=k))
    def rank(cols):
        # gaussian elimination over F2 on columns
        rows=[[cols[j][i] for j in range(k)] for i in range(k)]
        r=0
        for c in range(k):
            piv=None
            for i in range(r,k):
                if rows[i][c]: piv=i;break
            if piv is None: continue
            rows[r],rows[piv]=rows[piv],rows[r]
            for i in range(k):
                if i!=r and rows[i][c]:
                    rows[i]=[(rows[i][j]^rows[r][j]) for j in range(k)]
            r+=1
        return r
    mats=[]
    for cols in itertools.product(V, repeat=k):
        if rank(cols)==k: mats.append(cols)
    return mats,V

def apply(M,k,x):
    # M columns
    return tuple(sum(x[i]*M[i][j] for i in range(k))%2 for j in range(k))

def q_from_basis(k, bfun, qbasis):
    V=list(itertools.product([0,1], repeat=k))
    q={}
    for x in V:
        val=sum(x[i]*qbasis[i] for i in range(k))
        for i in range(k):
            for j in range(i+1,k):
                val+=x[i]*x[j]*(2*bfun(i,j))
        q[x]=val%4
    return q

for k in range(1,5):
    mats,V=all_GL(k)
    # all symmetric b: upper triangular entries bits; require nondegenerate
    forms=[]
    for bits in itertools.product([0,1], repeat=k*(k+1)//2):
        B=[[0]*k for _ in range(k)]
        idx=0
        for i in range(k):
            for j in range(i,k):
                B[i][j]=B[j][i]=bits[idx]; idx+=1
        # nondegenerate
        # det over F2
        M=[row[:] for row in B]
        r=0
        for c in range(k):
            piv=None
            for i in range(r,k):
                if M[i][c]: piv=i;break
            if piv is None: continue
            M[r],M[piv]=M[piv],M[r]
            for i in range(k):
                if i!=r and M[i][c]:
                    M[i]=[M[i][j]^M[r][j] for j in range(k)]
            r+=1
        if r<k: continue
        bfun=lambda i,j,B=B: B[i][j]
        # qbasis compatible: 2*q(e_i) mod 4 = 2*b_ii mod 4 -> q_i in {0,1/2} if b_ii=0, {1/4,3/4} if b_ii=1
        choices=[[0,2] if B[i][i]==0 else [1,3] for i in range(k)]
        for qbasis in itertools.product(*choices):
            q=q_from_basis(k,bfun,qbasis)
            forms.append((tuple(map(tuple,B)),q))
    # dedupe by orbit under GL
    seen=set(); classes=[]
    for B,q in forms:
        key=(B,tuple(q[x] for x in V))
        if key in seen: continue
        # orbit
        orb=set()
        for M in mats:
            q2=tuple(q[apply(M,k,x)] for x in V)
            orb.add((B,q2))
        seen|=orb
        # stabilizer size = |GL|/|orb|
        classes.append((B,key[1],len(mats)//len(orb),len(orb)))
    print("k=",k,"#classes",len(classes))
    for B,q,stab,orb in classes:
        print("   B=",B,"Aut order",stab,"orbit",orb)
