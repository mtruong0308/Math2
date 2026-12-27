# Common exact helpers (Sage)
from sage.all import *
from sage.quadratic_forms.quadratic_form import QuadraticForm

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

def A1():
    return matrix(ZZ,[[2]])

def E7():
    # E7 Dynkin: branch at node 2 (0-indexed), arms lengths 1,2,3
    # center 0; arm1: 1; arm2: 2-3; arm3: 4-5-6
    edges=[(0,1),(0,2),(2,3),(0,4),(4,5),(5,6)]
    M=matrix(ZZ,7,7)
    for i in range(7): M[i,i]=2
    for i,j in edges: M[i,j]=-1; M[j,i]=-1
    return M

def E6():
    edges=[(0,1),(0,2),(2,3),(0,4),(4,5)]
    M=matrix(ZZ,6,6)
    for i in range(6): M[i,i]=2
    for i,j in edges: M[i,j]=-1; M[j,i]=-1
    return M

def A(n):
    M=matrix(ZZ,n,n)
    for i in range(n): M[i,i]=2
    for i in range(n-1): M[i,i+1]=-1; M[i+1,i]=-1
    return M

def load_grams(path):
    cls=[]
    for line in open(path):
        s=line.strip()
        if not s: continue
        rows=[[ZZ(x) for x in r.split(',')] for r in s.split(';')]
        cls.append(matrix(ZZ,rows))
    return cls

def discr_group(G):
    """Return (invariants D, U, V, gens x_i rational vectors over QQ) with U G V = D diagonal."""
    n=G.nrows()
    D,U,V=G.smith_form()
    ds=[ZZ(D[i,i]) for i in range(n)]
    # x_i = V.column(i)/d_i ; only for d_i>1
    gens=[]
    coords=[]
    for i in range(n):
        d=ds[i]
        if d>1:
            x=V.column(i)/d
            gens.append(x)
            coords.append(d)
    return ds,U,V,gens,coords

def class_coords(G,x):
    """Given x in L^* (rational vector), return its class coordinates in Z/d_i using SNF data."""
    n=G.nrows()
    D,U,V=G.smith_form()
    ds=[ZZ(D[i,i]) for i in range(n)]
    w=U*(G*x)
    w=[ZZ(w[i])%ds[i] for i in range(n)]
    # x_i = V.column(i)/d_i has G x_i = U^{-1} e_i, so U G x = sum c_i e_i mod D Z^n
    return tuple(w[i] for i in range(n) if ds[i]>1)

def qval(G,x):
    return (x*G*x)/2

def enumerate_disc(G):
    n=G.nrows()
    D,U,V,gens,coords=discr_group(G)
    elems=[]
    ranges=[range(d) for d in coords]
    import itertools
    for c in itertools.product(*ranges):
        x=sum((c[i]*gens[i] for i in range(len(gens))), start=vector(QQ,n,[0]*n))
        # reduce mod Z by representative? keep x as is; class determined by c
        elems.append((c,x))
    return D,U,V,gens,coords,elems

def act_on_disc(G,M,x):
    """Action of M (integer matrix acting on column vectors) on class of x in L^*/L; return coords."""
    n=G.nrows()
    D,U,V,gens,coords=discr_group(G)
    y=M*x
    return class_coords(G,y)
