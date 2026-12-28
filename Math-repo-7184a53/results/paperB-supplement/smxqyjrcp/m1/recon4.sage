from sage.all import *
import time, json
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
classes=[Q0.lll()]
idx=0
while idx < len(classes) and len(classes)<5:
    Q=classes[idx]
    for k in range(10):
        v=Q.find_primitive_p_divisible_vector__random(3)
        Qn=Q.find_p_neighbor_from_vec(3,v).lll()
        rn=len(Qn.short_vector_list_up_to_length(2)[1])
        dup=False
        for C in classes:
            if len(C.short_vector_list_up_to_length(2)[1])==rn and Qn.is_globally_equivalent_to(C): dup=True; break
        if not dup:
            classes.append(Qn)
            print("NEW", len(classes)-1, "roots", rn, flush=True)
            break
    idx+=1
data=[[[int(x) for x in row] for row in C.matrix().rows()] for C in classes]
json.dump(data, open('recon_grams.json','w'))
print("saved", len(classes), flush=True)
