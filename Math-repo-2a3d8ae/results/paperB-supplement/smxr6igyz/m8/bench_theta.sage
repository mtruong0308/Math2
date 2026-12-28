from sage.all import *
import time
def cartan_D(n):
    M = matrix(ZZ, n, n, 0)
    for i in range(n): M[i,i] = 2
    for i in range(n-3): M[i,i+1] = M[i+1,i] = -1
    M[n-3,n-2] = M[n-2,n-3] = -1
    M[n-3,n-1] = M[n-1,n-3] = -1
    return M
Q=QuadraticForm(ZZ,cartan_D(18))
for k in [3,5,7]:
    t=time.time(); s=Q.theta_series(k); print('theta_series',k,'time',time.time()-t, s.list()[:8], flush=True)
for L in [2,3,4,5]:
    t=time.time(); sv=Q.short_vector_list_up_to_length(L); print('sv length',L,'time',time.time()-t,'counts',[len(x) for x in sv], flush=True)
