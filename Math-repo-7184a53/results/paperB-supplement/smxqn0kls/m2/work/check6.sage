from sage.quadratic_forms.quadratic_form import QuadraticForm
from sage.matrix.constructor import matrix
def D(n):
    M=matrix(ZZ,n,n)
    for i in range(n): M[i,i]=2
    for i in range(n-3):
        M[i,i+1]=-1; M[i+1,i]=-1
    for j in [n-2,n-1]:
        M[n-3,j]=-1; M[j,n-3]=-1
    return M
G=D(6); print(G); print("det",G.det(), "posdef", G.is_positive_definite())
Q=QuadraticForm(ZZ,G)
reps=Q.orbits_lines_mod_p(3)
print(len(reps))
s=set()
for r in reps:
    # normalize
    v=[x for x in r]
    for x in v:
        if x!=0:
            inv=x**-1
            s.add(tuple(y*inv for y in v))
            break
print("normalized", len(s))
print("zero in reps", any(all(x==0 for x in r) for r in reps))
