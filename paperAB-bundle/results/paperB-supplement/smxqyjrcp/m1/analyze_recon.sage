from sage.all import *
import json
data=json.load(open('recon_grams.json'))
def components_of_roots(Q):
    n=Q.dim()
    G=Q.Hessian_matrix()
    vecs=Q.short_vector_list_up_to_length(3)[1:]
    roots=[vector(ZZ,v) for lst in vecs for v in lst]
    # dedupe (should unique)
    roots=list(dict.fromkeys([tuple(v) for v in roots]))
    roots=[vector(ZZ,v) for v in roots]
    N=len(roots)
    # inner product matrix, partition by graph edges (inner product !=0)
    adj=[set() for _ in range(N)]
    for i in range(N):
        for j in range(i+1,N):
            ip=roots[i]*G*roots[j]
            if ip!=0:
                adj[i].add(j); adj[j].add(i)
    seen=set(); comps=[]
    for i in range(N):
        if i in seen: continue
        stack=[i]; seen.add(i); comp=[]
        while stack:
            u=stack.pop(); comp.append(u)
            for v in adj[u]:
                if v not in seen: seen.add(v); stack.append(v)
        comps.append(comp)
    # identify each component by rank and root count (and determinant of span)
    out=[]
    for comp in comps:
        B=matrix(ZZ, [roots[i] for i in comp])
        # rank and gram
        rk=B.rank()
        # get Z-basis saturation? Use rows span lattice; compute Gram on independent subset maybe.
        # identify ADE by root count/rk
        nr=len(comp)
        out.append((rk,nr))
    return out, len(roots)
for i,Glist in enumerate(data):
    G=matrix(ZZ,Glist)
    Q=QuadraticForm(ZZ,G)
    try:
        comps,nr=components_of_roots(Q)
        print(i, "roots",nr, "components(rk,nroots)", sorted(comps), "det", G.det())
    except Exception as e:
        print(i, "err", e)
