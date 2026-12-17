from common import *
import time, itertools, json

classes14=load_grams('classes14.txt')
lattices = {
 'R10_D10': D(10),
 'R10_E8+A1^2': block_diagonal_matrix(E8(), matrix(ZZ,[[2,0],[0,2]])),
 'R14_D14': D(14),
 'R14_E8+D6': block_diagonal_matrix(E8(), D(6)),
 'R14_L4': classes14[2],
 'R14_L5': classes14[3],
}

def discr_structure(G):
    n=G.nrows()
    D,U,V,gens,coords=discr_group(G)
    elems=list(itertools.product(*[range(d) for d in coords]))
    vec={}
    q={}
    for c in elems:
        x=sum((c[i]*gens[i] for i in range(len(gens))), start=vector(QQ,n,[0]*n))
        vec[c]=x
        val=qval(G,x)
        q[c]=val-floor(val)
    # automorphisms of (A,q)
    basis=[tuple(1 if j==i else 0 for j in range(len(coords))) for i in range(len(coords))]
    auts=[]
    for imgs in itertools.product([c for c in elems if any(c)], repeat=len(coords)):
        mp={}
        for c in elems:
            res=[0]*len(coords)
            for i,ci in enumerate(c):
                for _ in range(ci):
                    res=[(res[j]+imgs[i][j])%coords[j] for j in range(len(coords))]
            mp[c]=tuple(res)
        if len(set(mp.values()))!=len(elems): continue
        if any(q[mp[c]]!=q[c] for c in elems): continue
        auts.append(mp)
    uniq={tuple(sorted(mp.items())):mp for mp in auts}
    auts=list(uniq.values())
    tau=None
    for mp in auts:
        if any(mp[c]!=c for c in elems): tau=mp
    return elems,q,auts,tau,vec,gens,coords,U,D

results={}
for name,G in lattices.items():
    t=time.time()
    print("="*60, flush=True)
    n=G.nrows()
    print(name, "rank", n, "det", G.det(), "even", all(G[i,i]%2==0 for i in range(n)), "posdef", G.is_positive_definite(), flush=True)
    elems,q,auts,tau,vec,gens,coords,U,D = discr_structure(G)
    mult={str(v):list(q.values()).count(v) for v in sorted(set(q.values()))}
    print("disc group mod", coords, "q multiplicities", mult, "|Aut(A,q)|", len(auts), flush=True)
    print("tau", {str(c):str(tau[c]) for c in elems} if tau else None, flush=True)
    Q=QuadraticForm(ZZ,G)
    aut_order=Q.number_of_automorphisms()
    print("|O(L)| =", aut_order, "mass contribution 1/|O| =", QQ(1)/aut_order, flush=True)
    t1=time.time()
    A=Q.automorphism_group()
    gens_A=A.gens()
    print("got", len(gens_A), "gens in", round(time.time()-t1,2), flush=True)
    idx={c:i for i,c in enumerate(elems)}
    gen_actions=[]
    gen_info=[]
    for j,M in enumerate(gens_A):
        M=M.matrix()
        assert M.transpose()*G*M==G
        perm={}
        for c in elems:
            x=vec[c]
            perm[c]=class_coords(G, M*x)
        assert all(q[perm[c]]==q[c] for c in elems)
        triv=all(perm[c]==c for c in elems)
        inv=(M*M==identity_matrix(ZZ,n))
        gen_actions.append(perm)
        gen_info.append((triv,inv,[idx[perm[c]] for c in elems]))
        print("  gen",j,"trivial_on_A",triv,"involution",inv,"action",[idx[perm[c]] for c in elems], flush=True)
    surj=any(not t for t,_,_ in gen_info)
    print("  SURJECTIVE:", surj, " (#gens with nontrivial action:", sum(1 for t,_,_ in gen_info if not t),")", flush=True)
    # involution outside kernel among listed generators?
    inv_out=[j for j,(triv,inv,ac) in enumerate(gen_info) if (not triv) and inv]
    print("  listed gens that are involutions outside kernel:", inv_out, flush=True)
    # save generators matrices to file for later
    import os
    os.makedirs('gens', exist_ok=True)
    with open('gens/'+name.replace('+','p').replace('^','').replace('_','')+'.txt','w') as f:
        # first line Gram; then gens separated
        f.write(';'.join(','.join(str(int(x)) for x in row) for row in G.rows())+'\n')
        for M in gens_A:
            f.write(';'.join(','.join(str(int(x)) for x in row) for row in M.matrix().rows())+'\n')
    print("  elapsed", round(time.time()-t,2), flush=True)
