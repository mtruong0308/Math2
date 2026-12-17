# Exact verification of discriminant form automorphism groups and outer actions
# for rank 1, A_n, D_n, E6.  Run: sage verify_discriminant_families.sage
from itertools import product
from sage.all import *

def disc_data(G):
    G=matrix(ZZ,G)
    n=G.nrows()
    D,U,V=G.smith_form()
    ds=[abs(D[i,i]) for i in range(n)]
    Ginv=G.inverse()
    Uinv=U.inverse()
    def tuple_of_z(z):
        y=U*vector(ZZ,z)
        return tuple(int(y[i] % ds[i]) for i in range(n))
    def z_of_tuple(t):
        y=vector(ZZ,[t[i] if ds[i]>1 else 0 for i in range(n)])
        return vector(ZZ,Uinv*y)
    def q(t):
        z=z_of_tuple(t)
        val=(z*Ginv*z)/2
        return val - floor(val)
    elems=list(product(*[range(d) for d in ds]))
    qvals={t:q(t) for t in elems}
    return ds,elems,qvals,U,D,Ginv

def aut_disc(G):
    G=matrix(ZZ,G); n=G.nrows()
    ds,elems,qvals,U,D,Ginv=disc_data(G)
    # brute force all group endomorphisms? Better Aut(A,q) as matrices between tuples;
    # for cyclic/disc small, enumerate all permutations preserving q and group law.
    # Use all group homomorphisms determined by images of generators; here invariant
    # factors have at most 2 generators and orders <= 16 in our tests.
    # We instead enumerate integer matrices modulo ds preserving group structure:
    # for our ranks <=12, discriminant group is cyclic or (Z/2)^2 or Z/4, so just
    # enumerate permutations of elems fixing 0 and preserving addition and q.
    add = lambda a,b: tuple((a[i]+b[i])%ds[i] for i in range(n))
    zero=tuple(0 for _ in range(n))
    nontriv=[e for e in elems if e!=zero]
    # generators of finite abelian group from invariant factors
    gens=[]
    for i,d in enumerate(ds):
        if d>1:
            v=[0]*n; v[i]=1; gens.append(tuple(v))
    autos=[]
    # enumerate images of generators among elements of correct order
    def order(e):
        k=1; cur=e
        while cur!=zero:
            cur=add(cur,e); k+=1
        return k
    def generate_images(pos, imgs):
        if pos==len(gens):
            # build map from sum n_i gen_i
            mp={}
            # enumerate all elements by coefficients
            coeff_ranges=[range(ds[i]) for i in range(n) if ds[i]>1]
            # map by direct coefficients aligned with nontriv invariant indices
            inds=[i for i,d in enumerate(ds) if d>1]
            for cs in product(*[range(ds[i]) for i in inds]):
                e=zero
                for c,i in zip(cs,inds):
                    v=[0]*n; v[i]=c; e=add(e,tuple(v))
                im=zero
                for c,img in zip(cs,imgs):
                    for _ in range(int(c)%ds[inds[0]] if False else 0): pass
                # simply add img c times
                im=zero
                for c,img in zip(cs,imgs):
                    for _ in range(int(c)): im=add(im,img)
                if e in mp and mp[e]!=im:
                    return False
                mp[e]=im
            if len(mp)!=len(elems) or len(set(mp.values()))!=len(elems): return False
            if any(qvals[mp[e]]!=qvals[e] for e in elems): return False
            autos.append(tuple(mp[g] for g in gens))
            return False
        g=gens[pos]
        og=order(g)
        for cand in elems:
            if order(cand)==og:
                if generate_images(pos+1,imgs+[cand]): return True
        return False
    generate_images(0,[])
    return ds,elems,qvals,autos,gens

def action_on_tuple(G,M,t):
    G=matrix(ZZ,G); n=G.nrows()
    D,U,V=G.smith_form(); ds=[abs(D[i,i]) for i in range(n)]
    T=G*matrix(QQ,M)*G.inverse()
    assert all(x in ZZ for x in T.list()), (G,M,T)
    T=matrix(ZZ,T)
    A=U*T*U.inverse()
    y=vector(ZZ,t)
    yp=A*y
    return tuple(int(yp[i] % ds[i]) for i in range(n))

def cartan_A(n):
    G=matrix(ZZ,n,n,0)
    for i in range(n):
        G[i,i]=2
        if i+1<n: G[i,i+1]=G[i+1,i]=-1
    return G

def basis_D(n):
    # columns alpha_i=e_i-e_{i+1} for i<n, alpha_n=e_{n-1}+e_n in Z^n
    B=matrix(ZZ,n,n,0)
    for i in range(n-1):
        B[i,i]=1; B[i+1,i]=-1
    B[n-2,n-1]=1; B[n-1,n-1]=1
    return B

def cartan_D(n):
    B=basis_D(n)
    return B.transpose()*B

print("=== Rank 1 ===")
for N in range(2,33,2):
    G=matrix(ZZ,[[N]])
    ds,elems,qvals,autos,gens=aut_disc(G)
    print(f"N={N:2d} ds={ds} |Aut|={len(autos)} elements={autos}")

print("\n=== A_n ===")
for n in range(2,16):
    G=cartan_A(n)
    ds,elems,qvals,autos,gens=aut_disc(G)
    # outer -I action on a generator
    inds=[i for i,d in enumerate(ds) if d>1]
    gen=[0]*len(ds); gen[inds[0]]=1; gen=tuple(gen)
    im=action_on_tuple(G,-identity_matrix(ZZ,n),gen)
    print(f"A_{n:2d} det={abs(G.det())} ds={ds} |Aut|={len(autos)} outer_img(-I)={im}")

print("\n=== D_n ===")
for n in range(5,17):
    G=cartan_D(n)
    ds,elems,qvals,autos,gens=aut_disc(G)
    B=basis_D(n)
    Mcoord=diagonal_matrix(ZZ,[-1]+[1]*(n-1))
    M=B.inverse()*Mcoord*B
    assert all(x in ZZ for x in M.list())
    M=matrix(ZZ,M)
    assert M.transpose()*G*M==G
    # action on generators; report generated image size
    gen_tuples=[]
    for i,d in enumerate(ds):
        if d>1:
            v=[0]*len(ds); v[i]=1; gen_tuples.append(tuple(v))
    imgs=[action_on_tuple(G,M,g) for g in gen_tuples]
    print(f"D_{n:2d} det={abs(G.det())} ds={ds} |Aut|={len(autos)} outer_img={imgs}")

print("\n=== E6 (Cartan) ===")
# Cartan E6: chain 1-3-4-5-6 with node2 attached to1 (indexing 1..6)
E6=matrix(ZZ,[[2,-1,-1,0,-1,0],
              [-1,2,0,0,0,0],
              [-1,0,2,-1,0,0],
              [0,0,-1,2,0,0],
              [-1,0,0,0,2,-1],
              [0,0,0,0,-1,2]])
ds,elems,qvals,autos,gens=aut_disc(E6)
gen=tuple([1 if d>1 else 0 for d in ds])
im=action_on_tuple(E6,-identity_matrix(ZZ,6),gen)
print(f"E6 det={abs(E6.det())} ds={ds} |Aut|={len(autos)} outer_img(-I)={im}")
