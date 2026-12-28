import sys, itertools
sys.path.insert(0, '.')
from lattice import lattice_mg, signature, det
from metric import MG, isometry_search
import sympy as sp

def is_posdef(G):
    n=len(G)
    A=[[sp.Rational(G[i][j]) for j in range(n)] for i in range(n)]
    for k in range(n):
        if A[k][k] <= 0: return False
        for i in range(k+1,n):
            f=A[i][k]/A[k][k]
            for j in range(k,n):
                A[i][j]-=f*A[k][j]
            for j in range(k,n):
                A[j][i]=A[i][j]
    return True

def target_mg(blocks):
    return MG.from_blocks(blocks)

def mg_key(g):
    # canonical-ish key: mods + value distribution
    return (g.mods, tuple(sorted(g.value_dist().items())))

def match(g, target):
    return g.mods==target.mods and g.value_dist()==target.value_dist()

# target blocks catalogue
targets = {}
for r in range(1,9):
    for t in [1,3,5,7]:
        if r==1 and t not in (1,3): continue
        targets[('C',r,t)] = MG.from_blocks([('C',r,t)])
        targets[('Cneg',r,t)] = MG.from_blocks([('C',r,t)]).neg()
for r in range(1,5):
    targets[('E',r)] = MG.from_blocks([('E',r)])
    targets[('F',r)] = MG.from_blocks([('F',r)])

def report(G, label=""):
    mg = lattice_mg(G)
    sig,(p,q) = signature(G)
    c = mg.gauss_c()[0]
    hits=[]
    for name,T in targets.items():
        if mg.mods==T.mods and mg.value_dist()==T.value_dist():
            hits.append(name)
    print("G=",G,"det",det(G),"sig",sig,"mods",mg.mods,"c",c,"hits",hits,label)
    return hits

if __name__ == "__main__":
    # graph family 2I + B, B entries 0,±1 symmetric
    print("=== graph search n=2,3,4 ===")
    for n in [2,3]:
        pairs = [(i,j) for i in range(n) for j in range(i+1,n)]
        for vals in itertools.product([-1,0,1], repeat=len(pairs)):
            G=[[2 if i==j else 0 for j in range(n)] for i in range(n)]
            for (i,j),v in zip(pairs,vals):
                G[i][j]=v; G[j][i]=v
            if not is_posdef(G): continue
            d=det(G)
            if d>0 and (d & (d-1)==0) and d<=256:
                report(G)
    print("=== graph search n=4 (sparse) ===")
    n=4
    pairs=[(i,j) for i in range(n) for j in range(i+1,n)]
    seen=set()
    for vals in itertools.product([-1,0,1], repeat=len(pairs)):
        # only matrices where number of nonzero offdiag >= n-1 (connected-ish)
        if sum(1 for v in vals if v) < n-1: continue
        G=[[2 if i==j else 0 for j in range(n)] for i in range(n)]
        for (i,j),v in zip(pairs,vals):
            G[i][j]=v; G[j][i]=v
        if not is_posdef(G): continue
        d=det(G)
        if d>0 and (d & (d-1)==0) and d<=256:
            # canonical key to avoid dup
            key=(d,)
            mg = lattice_mg(G)
            k=(mg.mods, tuple(sorted(mg.value_dist().items())))
            if k in seen: continue
            seen.add(k)
            report(G)
