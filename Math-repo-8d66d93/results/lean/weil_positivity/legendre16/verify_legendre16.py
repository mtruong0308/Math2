#!/usr/bin/env python3
"""
External numerical verification of the rational Cholesky certificates
read by Lean/Legendre16.lean.

Inputs:
  matrices_100dps.pkl : A^(0.5), A^(0.8) computed by dump_matrix100.py
                        (same formulas as results/kk_weil_positivity_matrix.py,
                         evaluated at 100 decimal digits)
  matrices_50dps.pkl  : independent 50-digit run
  cert_0_5.txt, cert_0_8.txt : rational lower-triangular factors L, and headers
                        `# L=.. c=.. eta=.. D=..`

Checks:
  1. 50-digit vs 100-digit max entry difference (numerical stability),
  2. exact rational B = L L^T + c I,
  3. max_{ij} |A_ij - B_ij| <= eta (with eta the value used in Lean),
  4. 16 * eta < c,
  5. smallest eigenvalue of A is positive (reported).

This is a high-precision floating-point check, not a formally verified
interval-arithmetic proof; the Lean file kernel-checks the algebraic
perturbation lemma and the concrete rational constants.
"""
import pickle, re, sys
from fractions import Fraction
import mpmath as mp

mp.mp.dps = 110

def load_cert(name):
    lines = open(name).read().strip().splitlines()
    hdr = lines[0][1:].strip()
    d = dict(re.findall(r'(\w+)=([^\s]+)', hdr))
    rows = []
    for line in lines[1:]:
        rows.append([Fraction(x) for x in line.split()])
    return d, rows

def to_mp(fr):
    return mp.mpf(fr.numerator) / mp.mpf(fr.denominator)

data100 = pickle.load(open('matrices_100dps.pkl', 'rb'))
data50 = pickle.load(open('matrices_50dps.pkl', 'rb'))

ok = True
for name, Lstr, cert in [('0.5', '0.5', 'cert_0_5.txt'), ('0.8', '0.8', 'cert_0_8.txt')]:
    d, L = load_cert(cert)
    c = mp.mpf(d['c'])
    eta = mp.mpf(d['eta'])
    A = mp.matrix([[mp.mpf(x) for x in row] for row in data100[Lstr]])
    A50 = mp.matrix([[mp.mpf(x) for x in row] for row in data50[Lstr]])
    diff50100 = max(abs(A[i,j] - A50[i,j]) for i in range(16) for j in range(16))
    # exact rational B = L L^T + c I
    eta_actual = mp.mpf(0)
    for i in range(16):
        for j in range(16):
            s = Fraction(0)
            for k in range(16):
                s += L[i][k] * L[j][k]
            if i == j:
                s += Fraction(d['c'])
            err = abs(A[i,j] - to_mp(s))
            if err > eta_actual:
                eta_actual = err
    eigs = mp.eigsy(A, eigvals_only=True)
    cond = (eta_actual <= eta) and (16 * eta < c) and (min(eigs) > 0)
    ok = ok and cond
    print(f"L={name}: max|A50-A100|={mp.nstr(diff50100,8)}")
    print(f"  c={d['c']} eta={d['eta']}  max|A-B|={mp.nstr(eta_actual,8)}  "
          f"16*eta={mp.nstr(16*eta,8)}  eta_actual<=eta: {eta_actual <= eta}  "
          f"16*eta<c: {16*eta < c}")
    print(f"  min eigenvalue(A) = {mp.nstr(min(eigs),25)}  >0: {min(eigs) > 0}")
    print(f"  rational entries of L: lower triangular with positive diagonal: "
          f"{all(L[i][j] == 0 for i in range(16) for j in range(i+1,16)) and all(L[i][i] > 0 for i in range(16))}")
print("PASS" if ok else "FAIL")
sys.exit(0 if ok else 1)
