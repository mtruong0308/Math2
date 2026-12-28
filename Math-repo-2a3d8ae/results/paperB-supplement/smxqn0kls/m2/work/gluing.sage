from common import *
from fractions import Fraction
import itertools

def disc_rep(G):
    """return list of (coords, vector x) for A_L and q values"""
    n=G.nrows()
    D,U,V,gens,coords=discr_group(G)
    elems=[]
    for c in itertools.product(*[range(d) for d in coords]):
        x=sum((c[i]*gens[i] for i in range(len(gens))), start=vector(QQ,n,[0]*n))
        elems.append((c,x))
    return elems

def qmod1(G,x):
    q=qval(G,x)
    return q-floor(q)

def bil(G,x,y):
    b=x*G*y  # b(x,y)=(x,y) since G is Gram with inner product x^T G y
    return b-floor(b)

# R = D12 + A1 + A1
R=block_diagonal_matrix(D(12), matrix(ZZ,[[2,0],[0,2]]))
print("R rank",R.nrows(),"det",R.det(),"posdef",R.is_positive_definite())
print("|O(R)| =", QuadraticForm(ZZ,R).number_of_automorphisms(), flush=True)
print("|O(D12)| =", QuadraticForm(ZZ,D(12)).number_of_automorphisms())
print("|O(A1^2)| =", QuadraticForm(ZZ,matrix(ZZ,[[2,0],[0,2]])).number_of_automorphisms())

elems=disc_rep(R)
# coordinates: D12 SNF for D12 has diag maybe [1...1,2,2]; A1^2 diag [2,2]; total 4 coords of mod2: first two from D12, last two from A1^2
D,U,V,gens,coords=discr_group(R)
print("disc coords mod", coords, "num elems", len(elems))
for c,x in elems:
    print(c, "q=",qmod1(R,x))

# enumerate isotropic nonzero elements
iso=[(c,x) for (c,x) in elems if c!=(0,)*len(coords) and qmod1(R,x)==0]
print("isotropic nonzero:", [(c, str(qmod1(R,x))) for c,x in iso])

# For each isotropic h, compute H^perp/H discriminant form.
# Elements y in A_R: y in H^perp iff b(h,y)=0 mod1. Quotient by H.
def gluing_form(R,h):
    elems=disc_rep(R)
    hc, hx = h
    # coordinates group law
    coords=[2]*4
    def cadd(a,b): return tuple((a[i]+b[i])%2 for i in range(4))
    def cneg(a): return a
    # list elems dict
    ed={c:x for c,x in elems}
    perp=[c for c,x in elems if (bil(R,hx,x)-floor(bil(R,hx,x)))==0]
    # H = {0,hc}
    H=[(0,0,0,0),hc]
    print("  |H^perp|",len(perp),"H size",len(H))
    # cosets: representative per H-orbit
    seen=set(); reps=[]
    for c in perp:
        if c in seen: continue
        reps.append(c)
        seen.add(c); seen.add(cadd(c,hc))
    print("  quotient order",len(reps),"reps",reps)
    # values on quotient: q(y) mod1 (since q(y+h)=q(y) if h isotropic and b(h,y)=0)
    vals=[(c,str(qmod1(R,ed[c]))) for c in reps]
    print("  quotient q values:",vals)
    # compute polar and aut maybe later
    return reps,ed

for h in iso:
    print("GLUE h =", h[0])
    gluing_form(R,h)

# Compare L4 with glue classes: check if L4/R glue is which
print("L4 aut", QuadraticForm(ZZ,load_grams('classes14.txt')[2]).number_of_automorphisms())
