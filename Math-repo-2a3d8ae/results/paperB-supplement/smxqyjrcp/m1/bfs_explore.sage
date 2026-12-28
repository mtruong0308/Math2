from sage.all import *
import time, json, pickle
from collections import Counter
def cartan_D(n):
    M = matrix(ZZ, n, n, 0)
    for i in range(n): M[i,i]=2
    for i in range(n-3): M[i,i+1]=M[i+1,i]=-1
    M[n-3,n-2]=M[n-2,n-3]=-1
    M[n-3,n-1]=M[n-1,n-3]=-1
    return M
def cartan_E8():
    return matrix(ZZ, [[2,-1,0,0,0,0,0,0],[-1,2,-1,0,0,0,0,0],[0,-1,2,-1,0,0,0,-1],
                       [0,0,-1,2,-1,0,0,0],[0,0,0,-1,2,-1,0,0],[0,0,0,0,-1,2,-1,0],
                       [0,0,0,0,0,-1,2,0],[0,0,-1,0,0,0,0,2]])
G0 = block_diagonal_matrix([matrix(ZZ,[[2]]), cartan_D(6), cartan_E8(), cartan_E8()])
Q0 = QuadraticForm(ZZ, G0)
def invariant(Q):
    vecs=Q.short_vector_list_up_to_length(2)[1]
    roots=[vector(ZZ,v) for v in set(tuple(v) for v in vecs)]
    N=len(roots)
    if N==0: return (0,(),0,0)
    Gm=Q.Hessian_matrix()
    M=matrix(ZZ, roots)
    IP=M*Gm*M.transpose()
    adj=[[] for _ in range(N)]
    for i in range(N):
        row=IP[i]
        for j in range(i+1,N):
            if row[j]!=0:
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
        out.append((B.rank(),len(comp)))
    H=M.hermite_form(); nz=[row for row in H.rows() if any(row)]
    GB=matrix(ZZ,nz)*Gm*matrix(ZZ,nz).transpose()
    return (N, tuple(sorted(out)), int(GB.det()), len(nz))
set_random_seed(123)
classes=[Q0.lll()]
invs=[invariant(classes[0])]
print("start", invs[0], flush=True)
t0=time.time(); idx=0
maxc=150
while idx < len(classes) and time.time()-t0 < 200 and len(classes)<maxc:
    Q=classes[idx]
    t1=time.time()
    new_from=0
    for k in range(4):
        if time.time()-t0>200: break
        try:
            v=Q.find_primitive_p_divisible_vector__random(3)
            Qn=Q.find_p_neighbor_from_vec(3,v).lll()
            inv=invariant(Qn)
        except Exception as e:
            continue
        dup=False
        for j,C in enumerate(classes):
            if invs[j]==inv:
                if Qn.is_globally_equivalent_to(C): dup=True; break
        if not dup:
            classes.append(Qn); invs.append(inv)
            print(f"[{time.time()-t0:.1f}s] NEW #{len(classes)-1} from {idx}: {inv}", flush=True)
            new_from+=1
            break
    idx+=1
    if idx%10==0:
        print(f"  progress idx={idx} nclasses={len(classes)} t={time.time()-t0:.1f}s", flush=True)
print("DONE idx",idx,"classes",len(classes),"time",time.time()-t0, flush=True)
print("rank distribution",Counter(x[3] for x in invs), flush=True)
print("root counts",Counter(x[0] for x in invs), flush=True)
json.dump([[[int(x) for x in row] for row in C.matrix().rows()] for C in classes], open('bfs_classes.json','w'))
