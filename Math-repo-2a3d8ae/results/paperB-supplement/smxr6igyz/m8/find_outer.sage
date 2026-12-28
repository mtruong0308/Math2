from sage.all import *
def cartan_E6():
    return matrix(ZZ, [[2,-1,0,0,0,0],[-1,2,-1,0,0,0],[0,-1,2,-1,0,-1],[0,0,-1,2,-1,0],[0,0,0,-1,2,0],[0,0,-1,0,0,2]])
def cartan_D4():
    return matrix(ZZ,[[2,-1,0,0],[-1,2,-1,-1],[0,-1,2,0],[0,-1,0,2]])
for name,C in [('E6',cartan_E6()),('D4',cartan_D4())]:
    L=IntegralLattice(C)
    G=L.automorphisms()
    print(name,'order',G.order(), 'gens', len(G.gens()) if hasattr(G,'gens') else '?')
    # find involution matrix with P^2=I and nontrivial action on discriminant, not in Weyl? we can just collect involutions
    found=[]
    Imat=identity_matrix(ZZ,C.nrows())
    from itertools import islice
    cnt=0
    for P in G:
        cnt+=1
        Pm=matrix(ZZ,P)
        if Pm*Pm==Imat:
            # check action on discriminant: compute P on A_R via C^-1 P^-T C mod1; see whether non-identity on some generator
            Cinv=C.change_ring(QQ).inverse()
            # action matrix on dual coords is Cinv*P^-T*C
            A=Cinv*Pm.transpose().inverse()*C
            # check if A ≡ I mod Z (trivial) or not
            triv=all((A[i,j] - (1 if i==j else 0)).denominator()==1 for i in range(C.nrows()) for j in range(C.nrows()))
            if not triv:
                found.append(Pm)
                if len(found)>=3: break
        if cnt>5000: break
    print(name,'found nontriv involutions',len(found),'scanned',cnt)
    if found:
        print(found[0])
        P=found[0]
        print('check PTC P', P.transpose()*C*P==C, 'P2', P*P==Imat, 'det',P.det())
