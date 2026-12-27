# Sage script: random p-neighbor exploration in rank 14 determinant 4
from sage.all import *
from sage.quadratic_forms.quadratic_form import QuadraticForm
import time, json, os

def D(n):
    M=matrix(ZZ,n,n)
    for i in range(n): M[i,i]=2
    for i in range(n-3):
        M[i,i+1]=-1; M[i+1,i]=-1
    for j in [n-2,n-1]:
        M[n-3,j]=-1; M[j,n-3]=-1
    return M

def E8():
    edges=[(0,1),(0,2),(2,3),(0,4),(4,5),(5,6),(6,7)]
    M=matrix(ZZ,8,8)
    for i in range(8): M[i,i]=2
    for i,j in edges: M[i,j]=-1; M[j,i]=-1
    return M

def gramstr(G):
    return ';'.join(','.join(str(int(x)) for x in row) for row in G.rows())

def load_classes(path):
    cls=[]
    if os.path.exists(path):
        for line in open(path):
            s=line.strip()
            if not s: continue
            rows=[[ZZ(x) for x in r.split(',')] for r in s.split(';')]
            G=matrix(ZZ,rows)
            cls.append(G)
    return cls

def save_class(path,G):
    with open(path,'a') as f:
        f.write(gramstr(G)+'\n')

mass = QQ(42151)/192824431607808000
print("target mass", mass, flush=True)

path='classes14.txt'
classes=load_classes(path)
# seeds
for G in [D(14), block_diagonal_matrix(E8(),D(6))]:
    if not any(QuadraticForm(ZZ,G).is_globally_equivalent_to(QuadraticForm(ZZ,H)) for H in classes):
        classes.append(G); save_class(path,G)
print("initial classes", len(classes), flush=True)

p=3
trials=40
t0=time.time()
newcount=0
for seed_idx in range(len(classes)):
    G0=classes[seed_idx]
    Q0=QuadraticForm(ZZ,G0)
    t1=time.time()
    found=0
    for k in range(trials):
        v=Q0.find_primitive_p_divisible_vector__random(p)
        Qn=Q0.find_p_neighbor_from_vec(p,v)
        Qn=Qn.lll()
        G=matrix(ZZ,Qn.Hessian_matrix())
        # check against classes
        isnew=True
        for H in classes:
            if Qn.is_globally_equivalent_to(QuadraticForm(ZZ,H)):
                isnew=False; break
        if isnew:
            classes.append(G); save_class(path,G); found+=1; newcount+=1
            print("new class from seed",seed_idx,"trial",k,"total",len(classes),"time",round(time.time()-t1,1), flush=True)
    print("seed",seed_idx,"done found",found,"elapsed",round(time.time()-t1,1),"total elapsed",round(time.time()-t0,1), flush=True)
print("TOTAL classes",len(classes),"new",newcount,"time",time.time()-t0, flush=True)
