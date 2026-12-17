from sage.all import *
import json, time
data=json.load(open('bfs_classes.json'))
classes=[QuadraticForm(ZZ,matrix(ZZ,g)).lll() for g in data]
print("loaded",len(classes))
import sys
sys.path.append('.')
# reuse invariant from bfs_explore? copy quickly
def invariant(Q):
    vecs=Q.short_vector_list_up_to_length(2)[1]
    roots=[vector(ZZ,v) for v in set(tuple(v) for v in vecs)]
    N=len(roots)
    if N==0: return (0,(),0,0)
    Gm=Q.Hessian_matrix(); M=matrix(ZZ, roots); IP=M*Gm*M.transpose()
    adj=[[] for _ in range(N)]
    for i in range(N):
        row=IP[i]
        for j in range(i+1,N):
            if row[j]!=0: adj[i].append(j); adj[j].append(i)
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
        B=matrix(ZZ,[roots[i] for i in comp]); out.append((B.rank(),len(comp)))
    H=M.hermite_form(); nz=[row for row in H.rows() if any(row)]
    GB=matrix(ZZ,nz)*Gm*matrix(ZZ,nz).transpose()
    return (N, tuple(sorted(out)), int(GB.det()), len(nz))
Q=classes[18]
print("class18 inv",invariant(Q),flush=True)
set_random_seed(1)
for trial in range(2):
    t=time.time(); v=Q.find_primitive_p_divisible_vector__random(3); t1=time.time()-t
    t=time.time(); Qn=Q.find_p_neighbor_from_vec(3,v).lll(); t2=time.time()-t
    t=time.time(); inv=invariant(Qn); t3=time.time()-t
    print(f"trial {trial}: v {t1:.2f}s neighbor+lll {t2:.2f}s invariant {t3:.2f}s inv={inv}",flush=True)
