from sage.all import *
import time
def cartan_D(n):
    M = matrix(ZZ, n, n, 0)
    for i in range(n): M[i,i] = 2
    for i in range(n-3): M[i,i+1] = M[i+1,i] = -1
    M[n-3,n-2] = M[n-2,n-3] = -1
    M[n-3,n-1] = M[n-1,n-3] = -1
    return M
G = cartan_D(18); Q = QuadraticForm(ZZ,G)
set_random_seed(1)
t=time.time()
v = Q.find_primitive_p_divisible_vector__random(3)
print('found vec time', time.time()-t, v, flush=True)
t=time.time()
Q2 = Q.find_p_neighbor_from_vec(3, v)
print('neighbor time', time.time()-t, 'det', Q2.det(), flush=True)
t=time.time(); Q2 = Q2.lll(); print('lll time', time.time()-t, flush=True)
t=time.time(); a=Q2.number_of_automorphisms(); print('aut time', time.time()-t, a, flush=True)
t=time.time(); eq=Q2.is_globally_equivalent_to(Q); print('equiv time', time.time()-t, eq, flush=True)
