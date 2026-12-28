import sys, itertools
sys.path.insert(0,'.')
from lattice import lattice_mg, signature, det
from metric import MG
from math import isqrt

def target_u(p,k,u):
    # u is +1 or -1 mod p representative of Legendre class; build MG for q = u x^2/p^k
    # choose representative u (1 or a nonresidue)
    return MG.from_blocks([('U',p,k,u)])

def same(mg,T):
    return mg.mods==T.mods and mg.value_dist()==T.value_dist()

def search_rank2(T, D, amax=30, bmax=30, verbose=False):
    hits=[]
    for a in range(-amax, amax+1):
        if a==0: continue
        for b in range(-bmax, bmax+1):
            for c in range(-amax, amax+1):
                if c==0 and b==0: continue
                dd=4*a*c-b*b
                if abs(dd)!=D: continue
                G=[[2*a,b],[b,2*c]]
                try:
                    mg=lattice_mg(G)
                except Exception:
                    continue
                if same(mg,T):
                    return G, signature(G)[0], mg
    return None

if __name__=="__main__":
    # prime powers odd <= 32 and selected larger
    blocks=[]
    for p,k in [(3,1),(3,2),(3,3),(3,4),(5,1),(5,2),(5,3),(7,1),(7,2),(11,1),(13,1),(17,1),(19,1),(23,1),(29,1),(31,1),(41,1),(43,1),(47,1),(53,1),(59,1),(61,1)]:
        D=p**k
        if D>81 and D not in (121,125): continue
        # Legendre symbol: choose u=1 square, and a nonresidue
        # find smallest nonresidue
        nr=None
        for a in range(2,p):
            if pow(a,(p-1)//2,p)==p-1:
                nr=a; break
        for u in [1,nr]:
            T=target_u(p,k,u)
            res=search_rank2(T,D,amax=25,bmax=25)
            if res:
                G,sig,mg=res
                print("p^k=%d u=%d: rank2 G=%s sig=%d c=%d"%(D,u,G,sig,mg.gauss_c()[0]))
            else:
                print("p^k=%d u=%d: no rank2 found"%(D,u))
