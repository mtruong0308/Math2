from sage.all import *
import json, time
data=json.load(open('bfs_classes.json'))
classes=[QuadraticForm(ZZ,matrix(ZZ,g)).lll() for g in data]
for i,Q in enumerate(classes):
    t=time.time()
    sl=Q.short_vector_list_up_to_length(3)
    n1=len(sl[1]); n2=len(sl[2])
    print(i,"roots",n1,"norm4",n2,"time",round(time.time()-t,3), flush=True)
