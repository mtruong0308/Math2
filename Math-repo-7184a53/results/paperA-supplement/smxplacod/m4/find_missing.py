import sys, itertools, numpy as np
sys.path.insert(0,'.')
from lattice import lattice_mg, signature, det
from metric import MG, isometry_search

def same(mg,T):
    return mg.mods==T.mods and mg.value_dist()==T.value_dist()

def det4_batch(G):
    a=G
    def minor3(M):
        return (M[:,0,0]*(M[:,1,1]*M[:,2,2]-M[:,1,2]*M[:,2,1])
               -M[:,0,1]*(M[:,1,0]*M[:,2,2]-M[:,1,2]*M[:,2,0])
               +M[:,0,2]*(M[:,1,0]*M[:,2,1]-M[:,1,1]*M[:,2,0]))
    res=np.zeros(len(G), dtype=np.int64)
    for j in range(4):
        sub=np.delete(G, j, axis=2)[:,1:,:]
        res += ((-1)**j)*a[:,0,j]*minor3(sub)
    return res

def random_pd4(targets, N=1500000, seed=11, maxdiag=8, maxoff=5):
    rng=np.random.default_rng(seed)
    found={}
    batch=N//10
    idx=[(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
    for _ in range(10):
        G=np.zeros((batch,4,4), dtype=np.int64)
        diag=rng.choice(np.arange(2,maxdiag+1,2), size=(batch,4))
        off=rng.integers(-maxoff, maxoff+1, size=(batch,6))
        for i in range(4): G[:,i,i]=diag[:,i]
        for k,(i,j) in enumerate(idx):
            G[:,i,j]=off[:,k]; G[:,j,i]=off[:,k]
        d1=G[:,0,0]
        d2=G[:,0,0]*G[:,1,1]-G[:,0,1]**2
        d3=(G[:,0,0]*(G[:,1,1]*G[:,2,2]-G[:,1,2]**2)
            -G[:,0,1]*(G[:,0,1]*G[:,2,2]-G[:,1,2]*G[:,0,2])
            +G[:,0,2]*(G[:,0,1]*G[:,1,2]-G[:,1,1]*G[:,0,2]))
        d4=det4_batch(G)
        mask=(d1>0)&(d2>0)&(d3>0)&(d4>0)&np.isin(d4,list(targets))
        for Gmat,dd in zip(G[mask],d4[mask]):
            dd=int(dd)
            if dd in found: continue
            Gl=[[int(x) for x in row] for row in Gmat]
            mg=lattice_mg(Gl)
            # check which target
            nr=None
            for p in [dd]:
                for a in range(2,p):
                    if pow(a,(p-1)//2,p)==p-1: nr=a; break
            if nr is None: continue
            T=MG.from_blocks([('U',dd,1,nr)])
            if same(mg,T):
                found[dd]=Gl
                print("FOUND pd4 det",dd,Gl, flush=True)
            if len(found)==len(set(targets)): return found
    return found

def find_rank2(T, D, amax=80, bmax=120, cmax=80):
    """efficient search 4ac-b^2 = +-D."""
    for sign in [1,-1]:
        target=sign*abs(D)
        for a in range(-amax,amax+1):
            if a==0: continue
            for b in range(0,bmax+1):
                num=target+b*b
                if num % (4*a): continue
                c=num//(4*a)
                if abs(c)>cmax: continue
                G=[[2*a,b],[b,2*c]]
                try:
                    mg=lattice_mg(G)
                except Exception:
                    continue
                if same(mg,T):
                    return G
    return None

if __name__=="__main__":
    found=random_pd4({17,41,73,89,97,113}, N=1500000, seed=13, maxdiag=8, maxoff=5)
    print("random pd4 results:", {k:v for k,v in found.items()})
