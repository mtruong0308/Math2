from sage.quadratic_forms.quadratic_form import QuadraticForm
from sage.matrix.constructor import matrix
import time

def D(n):
    M=matrix(ZZ,n,n)
    for i in range(n): M[i,i]=2
    for i in range(n-3):
        M[i,i+1]=-1; M[i+1,i]=-1
    for j in [n-2,n-1]:
        M[n-3,j]=-1; M[j,n-3]=-1
    return M

Q = QuadraticForm(ZZ, D(6))
print("aut", Q.number_of_automorphisms())
t=time.time()
print("mass", Q.conway_mass(), "time", time.time()-t)
t=time.time()
reps = Q.orbits_lines_mod_p(3)
print("num orbit reps lines mod 3:", len(reps), "time", time.time()-t)
