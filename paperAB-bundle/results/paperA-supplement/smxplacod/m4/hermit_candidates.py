import sys, itertools, cmath
sys.path.insert(0,'.')
from fractions import Fraction
from enum_small import all_classes
from metric import MG
from cyc import sum_roots, cyc_is_real, cyc_conj

def twisted_gauss(g, chi_phase):
    """sum_{a in A} exp(2 pi i (q(a) + <chi,a>)) as complex float (exact Cyc too)."""
    vals=[]
    for x in g.elem():
        lin=sum(chi_phase[i]*x[i] for i in range(g.r))  # Fraction
        vals.append((g.q(x)+lin)%1)
    s,M=sum_roots(vals,1)
    return s.as_float()

def characters(g):
    """all characters of A as tuples of Fractions coeffs chi_i mod 1 (linear forms)."""
    # characters: k_i in range(n_i), phase=sum k_i x_i / n_i
    return itertools.product(*[range(n) for n in g.mods])

def hermitian_cosine_signature(g):
    """Signature of H_{x,y}=2cos(2 pi q(x-y)) = 2 Re(e^{2 pi i q(x-y)}).
    Eigenvalues are 2 Re sum_x e^{2pi i q(x)} chi(x) = 2 Re tau_chi."""
    signs=[]
    for k in characters(g):
        chi_phase=tuple(Fraction(ki, ni) for ki,ni in zip(k,g.mods))
        lam=twisted_gauss(g, chi_phase)
        re=lam.real
        if abs(re)<1e-7: signs.append(0)
        else: signs.append(1 if re>0 else -1)
    return sum(signs), signs.count(0), len(signs)

def is_twist_real(g):
    vd=g.value_dist()
    return all(vd.get(v,0)==vd.get((-v)%1,0) for v in vd)

if __name__=="__main__":
    print("=== signature of Hermitian cosine form H_q(x,y)=2cos(2pi q(x-y)) for real classes <=32 ===")
    from collections import Counter
    cc=Counter()
    rows=[]
    for N in range(1,33):
        for g in all_classes(N):
            if not is_twist_real(g): continue
            c=g.gauss_c()[0]
            sig,zeros,dim=hermitian_cosine_signature(g)
            cc[(c,sig%8 if zeros==0 else 'deg')]+=1
            rows.append((N,g.mods,c,sig,zeros,dim))
    print("pairing (c, sig mod8):", dict(cc))
    for r in rows[:20]:
        print("N=%2d mods=%-16s c=%d sig=%4d zeros=%d dim=%d"%r)
