from sage.all import *
import json, time
data=json.load(open('recon_grams.json'))
for idx in [0,1,2,3,4]:
    G=matrix(ZZ,data[idx])
    Q=QuadraticForm(ZZ,G)
    vecs=Q.short_vector_list_up_to_length(2)[1]
    roots=[vector(ZZ,v) for v in set(tuple(v) for v in vecs)]
    N=len(roots)
    Gm=Q.Hessian_matrix()
    M=matrix(ZZ, roots)
    IP=M*Gm*M.transpose()
    adj=[[] for _ in range(N)]
    for i in range(N):
        for j in range(i+1,N):
            if IP[i,j]!=0:
                adj[i].append(j); adj[j].append(i)
    seen=set(); comps=[]
    for i in range(N):
        if i in seen: continue
        stack=[i]; seen.add(i); comp=[]
        while stack:
            u=stack.pop(); comp.append(u)
            for v in adj[u]:
                if v not in seen: seen.add(v); stack.append(v)
        comps.append(comp)
    out=[]
    for comp in comps:
        B=matrix(ZZ,[roots[i] for i in comp])
        rk=B.rank()
        out.append((rk,len(comp)))
    H=M.hermite_form()
    nz=[row for row in H.rows() if any(row)]
    GB=matrix(ZZ, nz)*Gm*matrix(ZZ, nz).transpose()
    print(idx, "roots",N, "components(rk,nr)", sorted(out), "det root lattice", GB.det(), "rank", len(nz), flush=True)
