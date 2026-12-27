from sage.all import *
from sage.quadratic_forms.quadratic_form import QuadraticForm
import time
def load_classes(path):
    cls=[]
    for line in open(path):
        s=line.strip()
        if not s: continue
        rows=[[ZZ(x) for x in r.split(',')] for r in s.split(';')]
        cls.append(matrix(ZZ,rows))
    return cls
classes=load_classes('classes14.txt')
print("num classes",len(classes))
mass = QQ(42151)/192824431607808000
mtot=QQ(0)
for i,G in enumerate(classes):
    Q=QuadraticForm(ZZ,G)
    t=time.time()
    roots=Q.short_vector_list_up_to_length(3)
    # roots are vectors x with Q(x)<=3? short_vector_list_up_to_length(n) gives Q(x)<=n? check
    n2=len(roots[2]) if len(roots)>2 else None
    print("class",i,"det",Q.det(),"shortvec counts",[len(roots[k]) if k<len(roots) else None for k in range(len(roots))],"time",round(time.time()-t,2), flush=True)
    t=time.time()
    aut=Q.number_of_automorphisms()
    print("   aut",aut,"time",round(time.time()-t,2), flush=True)
    mtot+=QQ(1)/aut
print("mass sum", mtot, "target", mass, "equal", mtot==mass, "residual", mass-mtot)
