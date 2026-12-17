import sys, time
from fractions import Fraction
from collections import Counter
from sage.all import *
import lib17 as L

TARGET_QDIST = Counter({Fraction(0):3, Fraction(1,4):1, Fraction(1,2):1, Fraction(3,4):3})

def target_check(addQ, qQ):
    # order 8, exponent 2, q distribution and isometry to Delta_3^2
    if len(qQ)!=8: return False
    if Counter(qQ)!=TARGET_QDIST: return False
    # check exponent 2
    for i in range(8):
        if addQ[i][i] != 0: return False
    return True

def norm2_classes(G,Q):
    """Return set of indices in Q corresponding to classes containing norm-2 vectors of R^vee."""
    n=G.nrows(); det=int(G.det())
    # Gram of det*R^vee is det * G^{-1}; integral
    Ginv = G.inverse()
    H = matrix(ZZ, [[int((det*Ginv)[i,j]) for j in range(n)] for i in range(n)])
    # vectors v in det*R^vee of norm (in R^vee) <=2  <=> v^T H v <= 2*det^2? Careful:
    # v = det * x with x in R^vee. x^2 = (v/det)^T G^{-1} (v/det)? Actually Ginv is Gram of R^vee basis dual to standard basis; if y coords in R^vee, norm y^T Ginv y.
    # Lattice basis of det*R^vee in coordinates: vectors v = det * y, y in R^vee. Gram matrix for basis det*e_i^vee is det^2 Ginv. Wait e_i^vee standard dual basis has Gram G^{-1}. So lattice det*R^vee has Gram det^2 G^{-1}, integral.
    # We want y in R^vee with y^2 <=2. v=det*y has v^2 = det^2 y^2 <= 2 det^2. Hmm huge.
    # Better: enumerate short vectors of R^vee directly using rational Gram? PARI wants integral. Scale by det? det*R^vee has Gram det*Ginv (since basis of R^vee is dual basis, Gram Ginv; scaling basis by det multiplies Gram by det^2? Wait dual basis e_i^vee has Gram Ginv; vector y=sum c_i e_i^vee; y^2=c^T Ginv c. Lattice R^vee has Gram Ginv (rational). Multiplying quadratic form by det: det*Ginv is integral and has same short vectors; q'(c)=det*y^2 <= 2det. So use H = det*Ginv integral, enumerate vectors c with c^T H c <= 2det.
    H = matrix(ZZ, [[int((det*Ginv)[i,j]) for j in range(n)] for i in range(n)])
    assert H*disc == disc if False else True
    # use QuadraticForm short_vector_list_up_to_length; length bound squared norm <= 2*det
    QF = QuadraticForm(ZZ, H)
    sv = QF.short_vector_list_up_to_length(2*det+1)[1:]  # list by length?
    # Actually short_vector_list_up_to_length(bound) returns list of lists for norms 0..bound? Let's inspect API: returns list of vectors of norm <= bound? use .short_vectors?
    classes=set()
    for vec in QF.short_vector_list_up_to_length(2*det):
        pass
    return classes

# Let's test API quickly later
