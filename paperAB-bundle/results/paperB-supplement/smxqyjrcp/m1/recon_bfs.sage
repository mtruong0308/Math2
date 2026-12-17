from sage.all import *
import time, json, sys
def cartan_A(n):
    M = matrix(ZZ, n, n, 0)
    for i in range(n): M[i,i]=2
    for i in range(n-1): M[i,i+1]=M[i+1,i]=-1
    return M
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
G = block_diagonal_matrix([matrix(ZZ,[[2]]), cartan_D(6), cartan_E8(), cartan_E8()])
Q0 = QuadraticForm(ZZ, G)
set_random_seed(42)
t0=time.time()
classes=[Q0.lll()]
invs=[(len(Q0.lll().short_vector_list_up_to_length(2)[1]))]
autos=[]
print("seed roots", len(Q0.short_vector_list_up_to_length(2)[1]), flush=True)
idx=0
max_classes=60
max_neighbors=10
while idx < len(classes) and len(classes) < max_classes and time.time()-t0 < 280:
    Q=classes[idx]
    # get roots
    roots=len(Q.short_vector_list_up_to_length(2)[1])
    if len(autos)<=idx:
        ta=time.time(); a=Q.number_of_automorphisms(); autos.append(a)
        print(f"class {idx}: roots={roots} aut={a} t_aut={time.time()-ta:.2f}s total_t={time.time()-t0:.1f}s nclasses={len(classes)}", flush=True)
    found=0
    for k in range(max_neighbors):
        try:
            v=Q.find_primitive_p_divisible_vector__random(3)
            Qn=Q.find_p_neighbor_from_vec(3,v).lll()
        except Exception as e:
            continue
        # quick invariants
        rn=len(Qn.short_vector_list_up_to_length(2)[1])
        dup=False
        for j,C in enumerate(classes):
            if invs[j]!=rn: continue
            if Qn.is_globally_equivalent_to(C):
                dup=True; break
        if not dup:
            classes.append(Qn); invs.append(rn)
            print(f"  NEW class {len(classes)-1} roots={rn} from {idx}", flush=True)
            break
    idx+=1
print("done idx", idx, "classes", len(classes), "time", time.time()-t0, flush=True)
for i,C in enumerate(classes):
    print(i, invs[i])
