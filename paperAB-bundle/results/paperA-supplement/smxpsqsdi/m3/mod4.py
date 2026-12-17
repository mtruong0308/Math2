"""Hermitian lattices over finite rings R = Z/4 (identity involution) and
R = Z[i]/4 (conjugation), with exact Gauss sums / Brown-type invariants."""
from fractions import Fraction
import cmath, math
from itertools import product

# ---------- R = Z/4, identity involution ----------
def brown_Z4_identity(H, n):
    """H symmetric n x n over Z/4 (entries ints mod 4).
    q(x) = x^T H x mod 4 on M=(Z/4)^n.  Brown invariant of Brown's Z/4-quadratic form,
    defined when H mod 2 is nondegenerate (det odd):
        G = sum_{x in (Z/4)^n} exp(2 pi i q(x)/4),  |G| = 2^{3n/2},
        exp(2 pi i beta/8) = G / 2^{3n/2}.
    Returns (beta, |G|, expected modulus)."""
    G = 0j
    for x in product(range(4), repeat=n):
        q = sum(x[i]*H[i][j]*x[j] for i in range(n) for j in range(n)) % 4
        G += cmath.exp(2j*math.pi*q/4)
    modG = abs(G)
    expected = 2**(3*n/2)
    if abs(modG-expected) > 1e-6:
        return None, modG, expected, G
    beta = int(round(cmath.phase(G)/(2*math.pi)*8)) % 8
    assert abs(cmath.exp(2j*math.pi*beta/8) - G/modG) < 1e-6
    return beta, modG, expected, G

def coker_Z4(H, n):
    """A = coker(H: (Z/4)^n -> (Z/4)^n), returned as list of coset reps and order."""
    # enumerate quotient (Z/4)^n / H(Z/4)^n
    images = set()
    for x in product(range(4), repeat=n):
        y = tuple(sum(H[i][j]*x[j] for j in range(n)) % 4 for i in range(n))
        images.add(y)
    elems = list(product(range(4), repeat=n))
    reps = []
    covered = set()
    for e in elems:
        if e in covered: continue
        reps.append(e)
        for im in images:
            covered.add(tuple((e[i]+im[i])%4 for i in range(n)))
    return reps, len(reps)

# ---------- R = Z[i]/4, conjugation ----------
# represent a+bi mod 4 as (a,b) ints mod 4
def cadd(x,y): return ((x[0]+y[0])%4, (x[1]+y[1])%4)
def cmul(x,y): return ((x[0]*y[0]-x[1]*y[1])%4, (x[0]*y[1]+x[1]*y[0])%4)
def cconj(x): return (x[0]%4, (-x[1])%4)

def hermitian_Zi4_quad(H, n):
    """H n x n Hermitian over Z[i]/4, entries (a,b) mod 4.
    q(x) = sum conj(x_i) H_ij x_j mod 4 in Z/4, x in R^n.
    Gauss sum G = sum_{x in R^n} exp(2 pi i q(x)/4)."""
    R = [(a,b) for a in range(4) for b in range(4)]
    G = 0j
    for x in product(R, repeat=n):
        s = 0
        for i in range(n):
            for j in range(n):
                # conj(x_i) * H_ij * x_j ; take real part? h(x,x) is fixed by conjugation -> in Z/4
                z = cmul(cmul(cconj(x[i]), H[i][j]), x[j])
                s += z[0]  # should be real; imaginary part cancels
        q = s % 4
        G += cmath.exp(2j*math.pi*q/4)
    return G

def coker_Zi4(H, n):
    R = [(a,b) for a in range(4) for b in range(4)]
    def matvec(x):
        out=[]
        for i in range(n):
            s=(0,0)
            for j in range(n):
                s=cadd(s,cmul(H[i][j],x[j]))
            out.append(s)
        return tuple(out)
    images=set()
    for x in product(R, repeat=n):
        images.add(matvec(x))
    elems=list(product(R, repeat=n))
    covered=set(); reps=[]
    for e in elems:
        if e in covered: continue
        reps.append(e)
        for im in images:
            covered.add(tuple(cadd(e[i],im[i]) for i in range(n)))
    return reps, len(reps)

if __name__=="__main__":
    print("=== R=Z/4, identity involution: unimodular symmetric H ===")
    tests = [
        ("rank1 (1)", [[1]], 1),
        ("rank1 (3)", [[3]], 1),
        ("rank2 I", [[1,0],[0,1]], 2),
        ("rank2 diag(1,3)", [[1,0],[0,3]], 2),
        ("rank2 diag(3,3)", [[3,0],[0,3]], 2),
        ("rank2 H=[[1,1],[1,0]]", [[1,1],[1,0]], 2),
        ("rank2 H=[[0,1],[1,0]]", [[0,1],[1,0]], 2),
        ("rank3 I", [[1,0,0],[0,1,0],[0,0,1]], 3),
        ("rank4 I", [[1,0,0,0],[0,1,0,0],[0,0,1,0],[0,0,0,1]], 4),
    ]
    for name,H,n in tests:
        beta,modG,expG,G = brown_Z4_identity(H,n)
        print(f"{name}: beta={beta}, |G|={modG:.3f}, expected={expG}, G={G:.3f}")

    print("\n=== R=Z/4, identity: non-unimodular H, coker and degeneracy ===")
    for name,H,n in [("H=(2)",[[2]],1), ("diag(2,1)",[[2,0],[0,1]],2), ("diag(2,2)",[[2,0],[0,2]],2),
                     ("H=[[2,1],[1,1]]",[[2,1],[1,1]],2), ("H=[[1,1],[1,3]]",[[1,1],[1,3]],2),
                     ("H=[[2,1],[1,2]]",[[2,1],[1,2]],2)]:
        reps,order = coker_Z4(H,n)
        print(name, "coker order", order, "det mod 4", (H[0][0]*H[1][1]-H[0][1]*H[1][0])%4 if n==2 else H[0][0]%4)

    print("\n=== R=Z[i]/4, conjugation: unimodular Hermitian H, Brown-type Gauss sums ===")
    # entries (a,b)
    I1=[[(1,0)]]
    I3=[[(3,0)]]
    Ii=[[(0,1)]]  # not Hermitian! (0,1)^* = (0,-1) != (0,1)
    I2=[[(1,0),(0,0)],[(0,0),(1,0)]]
    Hplus=[[(0,0),(1,0)],[(1,0),(0,0)]]
    for name,H in [("rank1 (1)",I1),("rank1 (3)",I3),("rank2 I",I2),("hyperbolic plane",Hplus)]:
        n=len(H)
        G=hermitian_Zi4_quad(H,n)
        modG=abs(G); M=16**n; exp=M**0.75
        print(f"{name}: |G|={modG:.3f}, |M|^(3/4)={exp:.3f}, phase/2pi*8={cmath.phase(G)/(2*math.pi)*8:.3f}, G={G:.3f}")
    print("\n=== R=Z[i]/4: non-unimodular Hermitian H ===")
    for name,H in [("H=(2)",[[(2,0)]]), ("H=(1+i)",[[(1,1)]]), ("H=[[1,2],[2,2]]",[[(1,0),(2,0)],[(2,0),(2,0)]])]:
        # check Hermitian
        n=len(H)
        ok=all(H[i][j]==cconj(H[j][i]) for i in range(n) for j in range(n))
        reps,order=coker_Zi4(H,n)
        print(name, "Hermitian",ok,"coker order",order)
