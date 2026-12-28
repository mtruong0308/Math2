from common import *
from sage.matrix.constructor import block_diagonal_matrix
import itertools

R=block_diagonal_matrix(D(12), matrix(ZZ,[[2,0],[0,2]]))
def vec_of(c):
    D,U,V,gens,coords=discr_group(R)
    return sum((c[i]*gens[i] for i in range(len(gens))), start=vector(QQ,14,[0]*14))
def glue_lattice(h):
    x0=vec_of(h)
    den=lcm([t.denominator() for t in x0])
    rows=[vector(ZZ,14,[den if i==j else 0 for j in range(14)]) for i in range(14)]
    rows.append(vector(ZZ,[ZZ(t*den) for t in x0]))
    M=matrix(ZZ,rows)
    H=M.hermite_form()
    B=matrix(ZZ,[r for r in H.rows() if any(r)])/den
    G=matrix(ZZ,B*R*B.transpose())
    return G,B,x0
G,B,x0=glue_lattice((0,1,1,1))
print("G=",G)
print("det",G.det(),"aut",QuadraticForm(ZZ,G).number_of_automorphisms())
# discr data
D,U,V,gens,coords=discr_group(G)
elems=list(itertools.product(*[range(d) for d in coords]))
vec={}
q={}
for c in elems:
    x=sum((c[i]*gens[i] for i in range(len(gens))), start=vector(QQ,14,[0]*14))
    vec[c]=x; val=qval(G,x); q[c]=val-floor(val)
print("coords",coords,"q",sorted(set(q.values())))
Q=QuadraticForm(ZZ,G)
A=Q.automorphism_group()
print("ngens",len(A.gens()))
ident={c:c for c in elems}
found=[]
for j,g in enumerate(A.gens()):
    M=g.matrix()
    assert M.transpose()*G*M==G
    perm={c: class_coords(G, M*vec[c]) for c in elems}
    triv=(perm==ident); inv=(M*M==identity_matrix(ZZ,14))
    print("gen",j,"triv",triv,"inv",inv,"action",[list(perm[c]) for c in elems])
    if (not triv) and inv:
        found.append((j,M))
if not found:
    # search products of pairs
    gs=[g.matrix() for g in A.gens()]
    for i in range(len(gs)):
        for j in range(i,len(gs)):
            M=gs[i]*gs[j]
            if M*M==identity_matrix(ZZ,14):
                perm={c: class_coords(G, M*vec[c]) for c in elems}
                if perm!=ident:
                    found.append(('pair',i,j,M))
    print("found pairs",len(found))
for item in found[:3]:
    if len(item)==2:
        j,M=item; print("GEN INV",j); print(M)
    else:
        _,i,j,M=item; print("PAIR INV",i,j); print(M)
