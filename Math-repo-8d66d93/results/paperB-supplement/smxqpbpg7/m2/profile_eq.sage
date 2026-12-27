from sage.all import *
import json, time
data=json.load(open('rank17_test100.json'))
Qs=[QuadraticForm(ZZ,matrix(ZZ,d['G'])) for d in data]
# time root counts and equivalence pairs same root count
for group in [[0,3],[1,2,5],[4,7],[10,11]]:
    for i in range(len(group)):
        for j in range(i+1,len(group)):
            a,b=group[i],group[j]
            t=time.time(); eq=Qs[a].is_globally_equivalent_to(Qs[b]); print(a,b,'eq',eq,'time',time.time()-t,flush=True)
# time theta short vector up to 4/6 on class 1
for k in [2,4,6,8]:
    t=time.time()
    L=Qs[1].short_vector_list_up_to_length(k)
    cnt=sum(len(x) for x in L)
    print('up to',k,'cnt',cnt,'time',time.time()-t,flush=True)
