from sage.all import *
import json,time
data=json.load(open('rank17_test100.json'))
d=data[1]
Q=QuadraticForm(ZZ,matrix(ZZ,d['G']))
set_random_seed(777)
for k in range(10):
    t=time.time(); v=Q.find_primitive_p_divisible_vector__random(3); t1=time.time()
    Qn=Q.find_p_neighbor_from_vec(3,v).lll(); t2=time.time()
    eq=Qn.is_globally_equivalent_to(Q); t3=time.time()
    print(k,'vec',round(t1-t,3),'nbr',round(t2-t1,3),'eq',round(t3-t2,3),'eqval',eq,flush=True)
