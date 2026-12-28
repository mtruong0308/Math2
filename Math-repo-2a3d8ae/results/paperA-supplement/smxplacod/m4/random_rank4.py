import sys, numpy as np
sys.path.insert(0,'.')
from lattice import lattice_mg, signature, det
from metric import MG

def det4_batch(G):
    # G shape (N,4,4) int64 -> determinant via explicit 3x3 minors
    a=G
    def minor3(M):
        return (M[:,0,0]*(M[:,1,1]*M[:,2,2]-M[:,1,2]*M[:,2,1])
               -M[:,0,1]*(M[:,1,0]*M[:,2,2]-M[:,1,2]*M[:,2,0])
               +M[:,0,2]*(M[:,1,0]*M[:,2,1]-M[:,1,1]*M[:,2,0]))
    res=np.zeros(len(G), dtype=np.int64)
    for j in range(4):
        sub=np.delete(G, j, axis=2)[:,1:,:]
        coef=(-1)**j * a[:,0,j]
        res += coef*minor3(sub)
    return res

def sample_search(targets, N=400000, seed=1, maxdiag=10, maxoff=5):
    rng=np.random.default_rng(seed)
    diag=rng.choice(np.arange(2,maxdiag+1,2), size=(N,4))
    off=rng.integers(-maxoff, maxoff+1, size=(N,6))
    G=np.zeros((N,4,4), dtype=np.int64)
    idx=[(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
    for i in range(4): G[:,i,i]=diag[:,i]
    for k,(i,j) in enumerate(idx):
        G[:,i,j]=off[:,k]; G[:,j,i]=off[:,k]
    # positivity: all leading principal minors >0
    d1=G[:,0,0]
    d2=G[:,0,0]*G[:,1,1]-G[:,0,1]**2
    d3=(G[:,0,0]*(G[:,1,1]*G[:,2,2]-G[:,1,2]**2)
        -G[:,0,1]*(G[:,0,1]*G[:,2,2]-G[:,1,2]*G[:,0,2])
        +G[:,0,2]*(G[:,0,1]*G[:,1,2]-G[:,1,1]*G[:,0,2]))
    d4=det4_batch(G)
    mask=(d1>0)&(d2>0)&(d3>0)&(d4>0)&np.isin(d4, list(targets))
    print("candidates:", mask.sum(), "det values:", np.unique(d4[mask]))
    out=[]
    for Gmat in G[mask]:
        Glist=[[int(x) for x in row] for row in Gmat]
        try:
            mg=lattice_mg(Glist)
        except Exception:
            continue
        out.append((Glist,int(round(np.linalg.det(Gmat))),mg))
    return out

if __name__=="__main__":
    targets={17,29,41,53,61,125,13,5}
    res=sample_search(targets, N=600000, seed=2, maxdiag=8, maxoff=5)
    seen=set()
    for G,dd,mg in res:
        key=(dd,mg.mods,tuple(sorted(mg.value_dist().items())))
        if key in seen: continue
        seen.add(key)
        sig,_=signature(G)
        print("det=%d sig=%d mods=%s a=%s c=%d G=%s"%(dd,sig,mg.mods,mg.a,mg.gauss_c()[0],G))
