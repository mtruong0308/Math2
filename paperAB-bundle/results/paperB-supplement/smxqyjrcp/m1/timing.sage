from sage.all import *
import time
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
Q = QuadraticForm(ZZ, G)
print("start", flush=True)
t=time.time()
v=Q.find_primitive_p_divisible_vector__random(3)
print("found v", v, "in", time.time()-t, flush=True)
t=time.time()
Qn=Q.find_p_neighbor_from_vec(3,v)
print("neighbor in", time.time()-t, flush=True)
t=time.time(); Qn=Qn.lll(); print("lll", time.time()-t, flush=True)
t=time.time(); print("eq?", Qn.is_globally_equivalent_to(Q), "in", time.time()-t, flush=True)
t=time.time(); print("aut", Qn.number_of_automorphisms(), "in", time.time()-t, flush=True)
