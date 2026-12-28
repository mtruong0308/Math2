from sage.all import *
import json,time
data=json.load(open('rank17_classes.json'))
for idx in [1,3,6]:
    d=data[idx]; Q1=QuadraticForm(ZZ,matrix(ZZ,d['G']))
    print('class',idx,'inv',d['inv'],flush=True)
    for k in range(3):
        v=Q1.find_primitive_p_divisible_vector__random(3)
        Qn=Q1.find_p_neighbor_from_vec(3,v).lll()
        t=time.time(); eq=Qn.is_globally_equivalent_to(Q1); print('  selfeq',eq,'time',round(time.time()-t,3),flush=True)
