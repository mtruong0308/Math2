from sage.all import *
import time

def bd(*Ms):
    n=sum(M.nrows() for M in Ms)
    B=matrix(ZZ,n,n,0); s=0
    for M in Ms:
        r=M.nrows(); B[s:s+r,s:s+r]=M; s+=r
    return B
A1=matrix(ZZ,[[2]])
G17=bd(A1,A1,RootSystem(['E',7]).cartan_matrix(),RootSystem(['E',8]).cartan_matrix())
Q=QuadraticForm(ZZ,G17)
print('start',flush=True)
t=time.time()
for k in range(5):
    v=Q.find_primitive_p_divisible_vector__random(3)
    print('vec',k,v,'time',time.time()-t,flush=True)
    t=time.time()
    Qn=Q.find_p_neighbor_from_vec(3,v)
    print('neighbor time',time.time()-t,'diag',Qn.matrix().diagonal()[:5],flush=True)
    t=time.time()
    Ql=Qn.lll()
    print('lll time',time.time()-t,flush=True)
    t=time.time()
    eq=Ql.is_globally_equivalent_to(Q)
    print('equiv time',time.time()-t,'eq',eq,flush=True)
    t=time.time()
