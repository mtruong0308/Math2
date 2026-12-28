from common import *
from sage.matrix.constructor import block_diagonal_matrix
R=block_diagonal_matrix(D(12), matrix(ZZ,[[2,0],[0,2]]))
ds,U,V,gens,coords=discr_group(R)
print("snf diag", ds)
print("U",U)
print("V",V)
for i,x in enumerate(gens): print("gen",i,x)
def vec_of(c): return sum((c[i]*gens[i] for i in range(len(gens))), start=vector(QQ,14,[0]*14))
for h in [(0,1,1,1),(1,0,1,1),(1,1,1,1)]:
    x0=vec_of(h)
    print("h",h,"x0",x0)
    den=lcm([t.denominator() for t in x0])
    rows=[vector(ZZ,14,[den if i==j else 0 for j in range(14)]) for i in range(14)]
    rows.append(vector(ZZ,[ZZ(t*den) for t in x0]))
    M=matrix(ZZ,rows)
    H=M.hermite_form()
    B=matrix(ZZ,[r for r in H.rows() if any(r)])/den
    G=matrix(ZZ,B*R*B.transpose())
    print("B=",B)
    print("G=",G)
    print("det",G.det())
    print()
