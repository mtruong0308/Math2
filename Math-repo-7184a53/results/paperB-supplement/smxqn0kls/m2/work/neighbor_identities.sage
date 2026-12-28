from common import *
from sage.matrix.constructor import block_diagonal_matrix
classes14=load_grams('classes14.txt')
# clean L4 from glue
R=block_diagonal_matrix(D(12), matrix(ZZ,[[2,0],[0,2]]))
def vec_of(c):
    D,U,V,gens,coords=discr_group(R)
    return sum((c[i]*gens[i] for i in range(len(gens))), start=vector(QQ,14,[0]*14))
def glue_lattice(h):
    x0=vec_of(h)
    den=lcm([t.denominator() for t in x0])
    rows=[vector(ZZ,14,[den if i==j else 0 for j in range(14)]) for i in range(14)]
    rows.append(vector(ZZ,[ZZ(t*den) for t in x0]))
    H=matrix(ZZ,rows).hermite_form()
    B=matrix(ZZ,[r for r in H.rows() if any(r)])/den
    return matrix(ZZ,B*R*B.transpose())
L4=glue_lattice((0,1,1,1))
L5=block_diagonal_matrix(E7(),E7())

def check_seed(Gname,G,v,p,targetname,target):
    Q=QuadraticForm(ZZ,G)
    Qn=Q.find_p_neighbor_from_vec(p,vector(ZZ,v)).lll()
    print(Gname,"--p=",p,"v=",v,"-->", targetname, Qn.is_globally_equivalent_to(QuadraticForm(ZZ,target)))
    # also check target matches saved class
print("clean L4 vs saved class14[2]:", QuadraticForm(ZZ,L4).is_globally_equivalent_to(QuadraticForm(ZZ,classes14[2])))
print("clean E7^2 vs saved class14[3]:", QuadraticForm(ZZ,L5).is_globally_equivalent_to(QuadraticForm(ZZ,classes14[3])))
print("clean E8+D6 vs saved class14[1]:", QuadraticForm(ZZ,block_diagonal_matrix(E8(),D(6))).is_globally_equivalent_to(QuadraticForm(ZZ,classes14[1])))
print("clean D14 vs saved class14[0]:", QuadraticForm(ZZ,D(14)).is_globally_equivalent_to(QuadraticForm(ZZ,classes14[0])))
# deterministic neighbors
check_seed('D10',D(10),(0,1,0,1,0,1,0,1,0,2),3,'E8+A1^2',block_diagonal_matrix(E8(),matrix(ZZ,[[2,0],[0,2]])))
check_seed('D14',D(14),(0,0,1,0,1,0,1,0,1,0,1,0,0,1),3,'L4',L4)
check_seed('E8+D6',block_diagonal_matrix(E8(),D(6)),(0,0,0,0,0,0,1,2,1,0,1,0,0,1),3,'E7^2',L5)
