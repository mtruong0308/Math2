import sys, os, json, time
from fractions import Fraction
from collections import Counter, defaultdict
from sage.all import *
import lib17 as L

TARGET_QDIST = Counter({Fraction(0):3, Fraction(1,4):1, Fraction(1,2):1, Fraction(3,4):3})

def is_target_quotient(addQ, qQ):
    if len(qQ)!=8: return False
    if Counter(qQ)!=TARGET_QDIST: return False
    if any(addQ[i][i]!=0 for i in range(8)): return False
    return True

def norm2_classes(G, Q):
    n = G.nrows(); det = int(G.det())
    Ginv = G.inverse()
    H = matrix(ZZ, [[int((det*Ginv)[i,j]) for j in range(n)] for i in range(n)])
    IL = IntegralLattice(H)
    sv = IL.short_vectors(2*det+1)
    S = set()
    for norm, vecs in enumerate(sv):
        if norm != 2*det: continue
        for c in vecs:
            cv = vector(ZZ, c)
            y = Ginv * cv
            key = tuple(L.to_frac(y[i]) % 1 for i in range(n))
            idx = Q.key_to_idx.get(key)
            if idx is not None and idx != 0:
                S.add(idx)
    return S

def full_H_list(G, Q, m):
    if m == 1:
        return [frozenset([0])] if Q.N==8 and Q.invariants==(2,2,2) and Q.qdist==TARGET_QDIST else []
    subs = Q.isotropic_subgroups(m)
    S = norm2_classes(G,Q)
    out=[]
    for H in subs:
        addQ,qQ,reps,cosets,coset_of,Hperp = Q.quotient(H)
        if not is_target_quotient(addQ,qQ): continue
        if len(H & S)==0:
            out.append(H)
    return out

def lattice_basis(G, Q, H):
    """Return row basis B (QQ matrix n x n) of L = preimage of H in R^vee."""
    n = G.nrows()
    if len(H)==1:
        return identity_matrix(QQ, n)
    vecs = [L.key_to_qq(Q.keys[h]) for h in H if h != 0]
    # common denominator
    D = 1
    for v in vecs:
        for x in v:
            from fractions import Fraction as F
            den = int(QQ(x).denominator())
            D = D * den // gcd(D, den)
    rows = []
    for i in range(n):
        r=[0]*n; r[i]=D; rows.append(r)
    for v in vecs:
        rows.append([int(QQ(x)*D) for x in v])
    A = matrix(ZZ, rows)
    Hnf = A.hermite_form()
    nz = [Hnf.row(i) for i in range(Hnf.nrows()) if any(Hnf.row(i))]
    assert len(nz)==n, (len(nz), n)
    B = matrix(QQ, nz) / D
    return B

def build_L_gram(G, Q, H):
    B = lattice_basis(G, Q, H)
    GL = B * G * B.transpose()
    assert all(x in ZZ for x in GL.list()), "nonintegral Gram"
    GL = matrix(ZZ, GL)
    assert all(GL[i,i]%2==0 for i in range(GL.nrows()))
    assert GL.det()==8, GL.det()
    assert GL.is_positive_definite()
    return B, GL

def perm_to_matrix_std(p):
    n=len(p)
    P=matrix(ZZ, n, n, 0)
    for j in range(n):
        P[p[j], j] = 1
    return P

def section_from_perm(G, Q, H, B, p):
    """Return column-convention section matrix M in basis B for outer perm p."""
    n=G.nrows()
    P=perm_to_matrix_std(p)
    # verify p preserves R isometry and H
    assert P.transpose()*G*P == G
    mp = Q.perm_on_module(p)
    assert {mp[h] for h in H} == set(H)
    # coeff matrix acting on rows of B: g(b_k)=b_k P^T = sum_l Mcoeff[k,l] b_l
    # rows: (B P^T) = Mcoeff B  => Mcoeff = B P^T B^{-1}
    Mcoeff = B * P.transpose() * B.inverse()
    assert all(x in ZZ for x in Mcoeff.list()), "section not integral in L basis"
    Mcoeff = matrix(ZZ, Mcoeff)
    M = Mcoeff.transpose()
    GL = B * G * B.transpose()
    GL = matrix(ZZ, GL)
    assert M.transpose()*GL*M == GL
    return M

def action_on_AL(Q, H, p):
    """Permutation sigma of the 8 cosets of H^perp/H induced by p; H preserved."""
    mp = Q.perm_on_module(p)
    assert {mp[h] for h in H} == set(H)
    addQ,qQ,reps,cosets,coset_of,Hperp = Q.quotient(H)
    sigma=[]
    for r in reps:
        y=mp[r]
        assert y in coset_of, (y, r)
        sigma.append(coset_of[y])
    assert sorted(sigma)==list(range(8)), sigma
    # verify isometry
    for i in range(8):
        assert qQ[sigma[i]]==qQ[i]
        for j in range(8):
            assert sigma[addQ[i][j]]==addQ[sigma[i]][sigma[j]]
    return tuple(sigma), (addQ,qQ,reps,cosets,coset_of,Hperp)

def is_nontrivial_sigma(sigma):
    return sigma != tuple(range(len(sigma)))
