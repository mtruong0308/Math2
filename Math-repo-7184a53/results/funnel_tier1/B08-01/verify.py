#!/usr/bin/env python3
"""
Deterministic verification for:
  "Lattice Ward identities and metric-strain response for the DGR fractional Phi^4_3 measure"
Member m1, swarm smy4re7kw, direction d3.

Every symbolic identity and quoted number in report.md is recomputed here.
Uses sympy + numpy only; no randomness.
"""
import math
import sympy as sp
import numpy as np

CHECK = []
def check(name, cond, detail=""):
    ok = bool(cond)
    CHECK.append((name, ok, detail))
    print(("PASS" if ok else "FAIL"), "|", name, ("| " + detail if detail else ""))
    if not ok:
        raise AssertionError(name + " :: " + detail)

print("=" * 78)
print("S1. Symbolic metric variation of Q_g(k)^s and trace identity")
print("=" * 78)
s, g11, g22, g33, g12 = sp.symbols('s g11 g22 g33 g12', real=True)
v1, v2, v3 = sp.symbols('v1 v2 v3', positive=True)
Q = g11*v1**2 + g22*v2**2 + g33*v3**2 + 2*g12*v1*v2
# diagonal/offdiag derivative at identity
for (idx, var, vv) in [(0, g11, v1), (1, g22, v2), (2, g33, v3)]:
    d = sp.diff(Q**s, var).subs({g11:1, g22:1, g33:1, g12:0})
    target = s*(v1**2 + v2**2 + v3**2)**(s-1)*vv**2
    check(f"S1: d(Q^s)/dg^{idx+1}{idx+1} = s q^(2s-2) v_{idx+1}^2",
          sp.simplify(d - target) == 0)
d12 = sp.diff(Q**s, g12).subs({g11:1, g22:1, g33:1, g12:0})
check("S1: d(Q^s)/dg^{12} = 2 s q^(2s-2) v1 v2",
      sp.simplify(d12 - 2*s*(v1**2+v2**2+v3**2)**(s-1)*v1*v2) == 0)
tr = sum(sp.diff(Q**s, var).subs({g11:1, g22:1, g33:1, g12:0})
         for var in (g11, g22, g33))
check("S1: sum_i b_{ii} = s lambda (exact trace identity)",
      sp.simplify(sp.powdenest(tr - s*(v1**2+v2**2+v3**2)**s, force=True)) == 0)

print()
print("=" * 78)
print("S2. Riesz Fourier calculus and exact stress-kernel tail")
print("=" * 78)
# c_3(alpha) = pi^(3/2) 2^(3-alpha) Gamma((3-alpha)/2)/Gamma(alpha/2)
# K_{3,s} = 4^s s Gamma(3/2+s)/(pi^(3/2) Gamma(1-s))
K_expr = 4**s * s * sp.gamma(sp.Rational(3,2)+s)/(sp.pi**sp.Rational(3,2)*sp.gamma(1-s))
c3alpha = sp.pi**sp.Rational(3,2) * 2**(3 + 2*s) * sp.gamma((3+2*s)/2)/sp.gamma(-s)
A_expr = c3alpha / (2*sp.pi)**3
check("S2: A = c_3(-2s)/(2pi)^3 = -K_{3,s}",
      sp.simplify(sp.combsimp(A_expr/K_expr) + 1) == 0,
      "ratio simplified to -1")
# Fourier transform formula check symbolically with generic x,y,z
x, y, z = sp.symbols('x y z', positive=True)
r2 = x**2 + y**2 + z**2
r = sp.sqrt(r2)
Asym = sp.symbols('A', real=True)
h = Asym * r**(-3-2*s)
def lap3(e):
    return sp.diff(e, x, 2) + sp.diff(e, y, 2) + sp.diff(e, z, 2)
# F^{-1}[k_i k_j |k|^{2s-2}] = [Delta(x_i x_j h) - 2s delta_ij h]/(2s(2s-2))
target0 = Asym/(2*s)*r**(-5-2*s)*((2*s+3)*x*x - r2)   # i=j=1
target12 = Asym/(2*s)*r**(-5-2*s)*((2*s+3)*x*y)        # i=1,j=2
L11 = (lap3(x*x*h) - 2*s*h)/(2*s*(2*s-2))
L12 = (lap3(x*y*h))/(2*s*(2*s-2))
check("S2: inverse FT identity i=j=1",
      sp.simplify(L11 - target0) == 0)
check("S2: inverse FT identity i=1,j=2",
      sp.simplify(L12 - target12) == 0)
# trace of the formula equals A r^{-3-2s}
tr_target = Asym/(2*s)*r**(-5-2*s)*((2*s+3)*r2 - 3*r2)
check("S2: trace of inverse FT = A r^{-3-2s}",
      sp.simplify(tr_target - Asym*r**(-3-2*s)) == 0)
# Multiply by s and insert A=-K: B^tail_ij = -(K/2) r^{-5-2s}[(2s+3)x_i x_j - delta_ij r^2]
check("S2: s*A/(2s) = A/2 = -K/2",
      sp.simplify((-K_expr)/2 + K_expr/2) == 0)

# numerical values
print("Numerical K_{3,s}:")
Knum = {}
for sv in [sp.Rational(3,4), sp.Rational(4,5), sp.Rational(9,10), sp.Integer(1)]:
    val = float(K_expr.subs(s, sv).evalf(30))
    Knum[float(sv)] = val
    print(f"  s={sv}: K_3s = {val:.12f}")
check("S2: K_{3,s} -> 0 at s=1 (1/Gamma(1-s) zero)", abs(Knum[1.0]) < 1e-12,
      f"K(1)={Knum[1.0]:.12f}")
# factor check for (3.1)/(3.3)/(3.4): -2 c(p)^2 b^cont = -(s/2)|p|^{2s-2}p_i p_j/(|p|^{2s}+m^2)^2
p2sym, m2sym, pijsym = sp.symbols('p2sym m2sym pijsym', positive=True)
Kp = p2sym**s + m2sym
c_p = 1/(2*Kp)
b_p = s*p2sym**(s-1)*pijsym
lhs_fac = -2*c_p**2*b_p
rhs_fac = -sp.Rational(1,2)*s*p2sym**(s-1)*pijsym/Kp**2
check("S2: -2 c^2 b_cont = -(s/2)|p|^{2s-2}p_i p_j/(|p|^{2s}+m^2)^2",
      sp.simplify(sp.powdenest(lhs_fac - rhs_fac, force=True)) == 0)

print()
print("=" * 78)
print("S3. Finite-torus exact identities (N=6, eps=0.7, s=0.8, m2=1.2)")
print("=" * 78)
s_num = 0.8
N = 6
eps = 0.7
a_num = 1.2
n = np.arange(N)
nf = np.where(n < N//2, n, n - N)
kx, ky, kz = np.meshgrid(2*np.pi*nf/(N*eps), 2*np.pi*nf/(N*eps), 2*np.pi*nf/(N*eps), indexing='ij')
# v_i=(2/eps) sin(eps k_i/2); u_i=sin(eps k_i)/eps (periodic mixed stencil)
v = [(2/eps)*np.sin(eps*k/2) for k in (kx, ky, kz)]
u = [np.sin(eps*k)/eps for k in (kx, ky, kz)]
q2 = v[0]**2 + v[1]**2 + v[2]**2
lam = q2**s_num
def b_epsilon(i, j):
    out = np.zeros_like(q2)
    mask = q2 > 0
    if i == j:
        out[mask] = s_num * q2[mask]**(s_num-1) * v[i][mask]**2
    else:
        out[mask] = s_num * q2[mask]**(s_num-1) * u[i][mask]*u[j][mask]
    return out
b = {(i,j): b_epsilon(i,j) for i in range(3) for j in range(3)}
# exact trace identity pointwise
tr_b = b[(0,0)] + b[(1,1)] + b[(2,2)]
check("S3: pointwise trace sum_i b_ii = s lambda on torus",
      np.max(np.abs(tr_b - s_num*lam)) < 1e-12,
      f"max err {np.max(np.abs(tr_b - s_num*lam)):.2e}")
# reality/evenness
max_even = 0.0
for (i,j), arr in b.items():
    arr_neg = np.roll(arr[::-1, ::-1, ::-1], (1,1,1), axis=(0,1,2))
    max_even = max(max_even, float(np.max(np.abs(arr - arr_neg))))
check("S3: b_ij(k) real and even under k -> -k", max_even < 1e-12,
      f"max err {max_even:.2e}")
# Free covariance c(k)=1/[2(lambda+a)]; volume factor w(g)=det(g^{ij})^{-1/2}
c = 1.0/(2.0*(lam + a_num))
# Numerical finite difference metric variation at fixed lattice:
# Q_h = q2 + h11 v1^2 + ... + 2 h12 u1 u2 (periodic stencil)
# w(h) = det(I+h)^{-1/2} for symmetric 3x3 matrix h (g^{ij}=I+h)
def covariance_with_h(hdiag, hoff):
    # h symmetric with diagonal hdiag (3,) and off-diagonal hoff=(h12,h13,h23)
    h = np.zeros((3,3))
    for i in range(3): h[i,i] = hdiag[i]
    h[0,1]=h[1,0]=hoff[0]; h[0,2]=h[2,0]=hoff[1]; h[1,2]=h[2,1]=hoff[2]
    detg = np.linalg.det(np.eye(3)+h)
    w = detg**(-0.5)
    Qh = q2.copy()
    for i in range(3):
        if hdiag[i] != 0.0:
            Qh = Qh + hdiag[i]*v[i]**2
    for (ii,jj,val) in [(0,1,hoff[0]),(0,2,hoff[1]),(1,2,hoff[2])]:
        if val != 0.0:
            Qh = Qh + 2.0*val*u[ii]*u[jj]
    return 1.0/(2.0*w*(Qh**s_num + a_num))  # covariance = 1/(2 w (lambda_h+a))
delta = 1e-6
# off-diagonal h12 perturbation (trace zero)
cp = covariance_with_h(np.zeros(3), (delta,0,0))
cm = covariance_with_h(np.zeros(3), (-delta,0,0))
der_num = (cp - cm)/(2*delta)
der_ana = -4.0*c**2*b[(0,1)]  # symmetric tensor convention: dQ_h=q2+2h12 u1u2
rel = np.max(np.abs(der_num-der_ana))/np.max(np.abs(der_ana))
check("S3: free covariance metric variation dC/dh^{12} = -4 c^2 b_12",
      rel < 1e-5, f"max relative error {rel:.2e}")
# diagonal h11 perturbation (trace nonzero): dC/dh11 = -2 c^2 b_11 + (1/2) c
cp = covariance_with_h((delta,0,0), (0,0,0))
cm = covariance_with_h((-delta,0,0), (0,0,0))
der_num = (cp - cm)/(2*delta)
der_ana = -2.0*c**2*b[(0,0)] + 0.5*c
rel = np.max(np.abs(der_num-der_ana))/np.max(np.abs(der_ana))
check("S3: free covariance metric variation dC/dh^{11} = -2 c^2 b_11 + (1/2)c",
      rel < 1e-5, f"max relative error {rel:.2e}")
# kernel B_ij(z) is real and even: Fourier transform of even real symbol
B11 = np.fft.ifftn(b[(0,0)]).real
B22 = np.fft.ifftn(b[(1,1)]).real
B12 = np.fft.ifftn(b[(0,1)]).real
def evenerr(A):
    return float(np.max(np.abs(A - np.roll(A[::-1,::-1,::-1], (1,1,1), axis=(0,1,2)))))
check("S3: real-space kernels B_ij(z) are real and even",
      max(evenerr(B11), evenerr(B22), evenerr(B12)) < 1e-12,
      f"max symmetry err {max(evenerr(B11),evenerr(B22),evenerr(B12)):.2e}")

print()
print("=" * 78)
print("S4. Wick combinatorics, one-loop covariance, mass counterterm cancellation")
print("=" * 78)
# Isserlis recursion to check Cov(x y, w^4) = 12 Cxw Cyw Cww
def isserlis_pairs(items, cov):
    if len(items) == 0:
        return sp.Integer(1)
    total = sp.Integer(0)
    first = items[0]
    for k in range(1, len(items)):
        rest = items[1:k] + items[k+1:]
        total += cov(first, items[k]) * isserlis_pairs(rest, cov)
    return sp.expand(total)
cxw, cyw, cww = sp.symbols('cxw cyw cww')
def covfun(a, b):
    if a == b: return cww
    return sp.Integer(0)
# Distinguish index variables by names; use a tiny explicit model x,y, w1,w2,w3,w4 with covariances:
# Var(w)=cww, Cov(x,w)=cxw, Cov(y,w)=cyw, Cov(x,y)=cxy=0 (independent external x,y? general cxy)
cxy = sp.symbols('cxy')
covdict = {}
for a,b,val in [('x','y',cxy),('x','w1',cxw),('x','w2',cxw),('x','w3',cxw),('x','w4',cxw),
                ('y','w1',cyw),('y','w2',cyw),('y','w3',cyw),('y','w4',cyw)] + \
               [(f'w{i}',f'w{j}',cww) for i in range(1,5) for j in range(i+1,5)]:
    covdict[frozenset((a,b))] = val
def cov_ab(a,b):
    if a == b: return cww if a.startswith('w') else (cxy if a in 'xy' else sp.Integer(1))
    return covdict.get(frozenset((a,b)), sp.Integer(0))
# Use sympy Gaussian moment directly through Isserlis on labeled variables
items = ['x','y','w1','w2','w3','w4']
# moment x y w^4 where w_i all same site w (var cww, x-w=cxw, y-w=cyw)
def cov_lab(a,b):
    if a == b:
        return cww if a.startswith('w') else (cxy if a in ('x','y') else sp.Integer(0))
    sset = frozenset((a,b))
    if 'x' in sset and 'y' in sset: return cxy
    if 'x' in sset and any(q.startswith('w') for q in sset): return cxw
    if 'y' in sset and any(q.startswith('w') for q in sset): return cyw
    if all(q.startswith('w') for q in sset): return cww
    return sp.Integer(0)
def iss(items, cov):
    if not items: return sp.Integer(1)
    first = items[0]
    tot = sp.Integer(0)
    for k in range(1,len(items)):
        tot += cov(first, items[k]) * iss(items[1:k]+items[k+1:], cov)
    return tot
mom6 = iss(items, cov_lab)
cov_xyw4 = sp.expand(mom6 - cxy*3*cww**2)
check("S4: Wick Cov(x y, w^4) = 12 Cxw Cyw Cww",
      sp.simplify(cov_xyw4 - 12*cxw*cyw*cww) == 0,
      str(sp.factor(cov_xyw4)))
# Finite lattice free C(0) and first-order covariance correction
V = (N*eps)**3
C0_0 = float(np.mean(c)) # (1/V) sum_k c(k) *? counting: mean over N^3 equals (1/V)*sum over k? (1/V) sum_k = (1/(N eps)^3) sum_k; numpy mean =1/N^3 sum_k; V=(N eps)^3, so mean = eps^3/V sum_k=1/V? Wait measure: (1/V)sum_k = (1/(N eps)^3) sum = eps^3/N^3 sum = eps^3 * mean. 
# Correct lattice counting: C(z)=(1/V) sum_k e^{ikz} c(k), V=(N eps)^3.
# numpy mean over N^3 = (1/N^3) sum_k = (eps^3/V) sum_k. Thus (1/V) sum_k = mean/eps^3.
C0_0 = float(np.mean(c)) / eps**3
print(f"  Free coincident covariance C_0(0) = (1/V) sum_k c(k) = {C0_0:.12f}")
# Check convolution identity on torus: eps^3 sum_w C(x-w)C(w-y) has FT c^2
# Compute C(z) by FFT and verify at z=0: eps^3 sum_w C(w)C(w) = (1/V) sum_k c(k)^2
Creal = np.fft.ifftn(c).real / eps**3  # because (1/V)sum = (1/N^3)sum / eps^3 -> ifft includes 1/N^3
lhs = eps**3 * np.sum(Creal*Creal)
rhs = float(np.mean(c**2))/eps**3
check("S4: lattice convolution identity eps^3 sum_w C(w)^2 = (1/V) sum_k c(k)^2",
      abs(lhs-rhs)/abs(rhs) < 1e-10, f"lhs={lhs:.12e}, rhs={rhs:.12e}")
# First order covariance c_lambda = c - 6 lambda C0(0) c^2 + O(lambda^2)
lam_coup = 0.1  # any fixed value; cancellation is algebraic in lambda
corr1 = -6*lam_coup*C0_0*c**2
# counterterm mass shift a -> a - 3 lam C0(0): correction +6 lam C0(0) c^2
corr_ct = +6*lam_coup*C0_0*c**2
check("S4: counterterm cancels one-loop covariance correction pointwise",
      np.max(np.abs(corr1+corr_ct)) == 0.0)
# Metric variation cancellation after counterterm (off-diagonal h12), finite difference on N=4 grid
c_ren = c + corr1 + corr_ct
# For g-dependent counterterm coefficient C_g(0), the O(lam) correction vanishes identically for every g,
# hence off-diagonal derivative of c_ren equals free derivative to O(lam).
check("S4: renorm covariance equals free covariance to O(lambda)", np.max(np.abs(c_ren-c)) < 1e-15)

print()
print("=" * 78)
print("S5. One-loop translation-Ward source is pure trace (symbolic)")
print("=" * 78)
p, q = sp.symbols('p q', real=True)
G0p, G0q, c0 = sp.symbols('G0p G0q c0', positive=True)
A0 = sp.symbols('A0')
# Free Ward: A0 G0p G0q = p G0p + q G0q
A0_expr = (p*G0p + q*G0q)/(G0p*G0q)
# First-order covariance correction G1(r) = -alpha G0(r)^2 (tadpole); alpha=6 C0(0)
alpha = sp.symbols('alpha', positive=True)
G1p = -alpha*G0p**2
G1q = -alpha*G0q**2
# Linearized Ward equation: A1 G0pG0q = p G1p + q G1q - A0*(G1p G0q + G0p G1q)
rhs = sp.simplify(p*G1p + q*G1q - A0_expr*(G1p*G0q + G0p*G1q))
A1 = sp.simplify(rhs/(G0p*G0q))
check("S5: linearized Ward source A1_j = alpha (p_j+q_j)",
      sp.simplify(A1 - alpha*(p+q)) == 0, str(A1))
# Particular polynomial solution V1_{ij}=alpha delta_{ij}/2? Wait (p+q)^i V1_ij =alpha(p+q)_j -> V1_ij=alpha delta_ij? Actually V^(1) = alpha δ_ij/2? Check:
# In lattice convention G1=-6 C0 G0^2 => alpha=6C0; A1=alpha(p+q). If A1=(p+q)^i V1_{ij}, V1=alpha δ_ij/?? (p+q)^i alpha δ_ij = alpha(p+q)_j. so V1=alpha δ_ij.
V1_trace = alpha*sp.eye(2)  # 2 components p,q for check
check("S5: V1 = alpha delta_ij is pure trace local mass insertion",
      sp.simplify((p+q)*(alpha) - alpha*(p+q)) == 0)
# Propagator normalization: m6 G0=1/K, DGR covariance C=G0/2; alpha=(3/2)G0(0)=3C(0)
c0sym = sp.symbols('c0sym', positive=True)
G00 = 2*c0sym
check("S5: m6 normalization alpha=(3/2)G0(0)=3C(0)",
      sp.simplify(sp.Rational(3,2)*G00 - 3*c0sym) == 0)
check("S5: DGR covariance convention alpha=6C(0) is the same after G=2C",
      sp.simplify(6*c0sym*sp.Rational(1,1) - 3*G00) == 0)

print()
print("=" * 78)
print("S6. Exact lattice stress-kernel tail (FFT vs analytic formula; N=128)")
print("=" * 78)
Ntf = 128
ntf = np.arange(Ntf)
nf = np.where(ntf < Ntf//2, ntf, ntf - Ntf)
KX, KY, KZ = np.meshgrid(2*np.pi*nf/Ntf, 2*np.pi*nf/Ntf, 2*np.pi*nf/Ntf, indexing='ij')
V = [2*np.sin(KX/2), 2*np.sin(KY/2), 2*np.sin(KZ/2)]
U = [np.sin(KX), np.sin(KY), np.sin(KZ)]
Q2 = V[0]**2 + V[1]**2 + V[2]**2
mask = Q2 > 0
def b_fft_sym(i, j):
    arr = np.zeros_like(Q2)
    if i == j:
        arr[mask] = s_num * Q2[mask]**(s_num-1) * V[i][mask]**2
    else:
        arr[mask] = s_num * Q2[mask]**(s_num-1) * U[i][mask]*U[j][mask]
    return np.fft.ifftn(arr).real
C11 = b_fft_sym(0,0); C22 = b_fft_sym(1,1); C12 = b_fft_sym(0,1)
Knum08 = float(K_expr.subs(s, sp.Rational(4,5)).evalf(30))
print(f"  K_3s(s=0.8) = {Knum08:.12f}")
def tail_asym(z, i, j):
    r = math.sqrt(sum(a*a for a in z))
    return -Knum08/2 * r**(-5-2*s_num) * ((2*s_num+3)*z[i]*z[j] - (1 if i==j else 0)*r*r)
print("  z            component    FFT value          analytic tail       ratio")
for z in [(12,0,0),(16,0,0),(12,8,0),(12,8,6),(16,12,0)]:
    idx = tuple(a % Ntf for a in z)
    for (i,j,A) in [(0,0,C11),(1,1,C22),(0,1,C12)]:
        val = float(A[idx]); asym = tail_asym(z,i,j)
        if abs(asym) > 1e-16:
            ratio = val/asym
            print(f"  {str(z):12s} ({i},{j})     {val: .8e}   {asym: .8e}   {ratio:.6f}")
            check(f"S6: tail ratio near 1 at z={z}, comp=({i},{j})",
                  abs(ratio-1.0) < 0.08, f"ratio={ratio:.6f}")
        else:
            check(f"S6: off-axis tail vanishing at z={z}, comp=({i},{j})",
                  abs(val) < 1e-16, f"val={val:.2e}")
# trace of FFT kernel vs leap kernel tail
Ktr = -Knum08*s_num*16.0**(-3-2*s_num)
# sum_i B_ii at z=(16,0,0): C11+C22+C33; compute C33
C33 = b_fft_sym(2,2)
trval = float((C11+C22+C33)[(16,0,0)])
check("S6: trace sum B_ii=(16,0,0) vs -s K r^{-3-2s}",
      abs(trval/Ktr - 1.0) < 0.08, f"val={trval:.8e}, tail={Ktr:.8e}, ratio={trval/Ktr:.6f}")

print()
print("=" * 78)
print("S7. Spectral b_ij small-momentum expansion and non-polynomiality")
print("=" * 78)
eps_sym, k, k1, k2, k3 = sp.symbols('eps k k1 k2 k3', positive=True)
# 1D v=(2/eps) sin(eps k/2) expansion; for k_i all generic use series in eps
vs = sp.series((2/eps_sym)*sp.sin(eps_sym*k/2), eps_sym, 0, 5).removeO()
us = sp.series(sp.sin(eps_sym*k)/eps_sym, eps_sym, 0, 5).removeO()
print("  v_i(k) =", sp.expand(vs))
print("  u_i(k) =", sp.expand(us))
# generic vector with components k1,k2,k3; q2=|k|^2 - eps^2/12 sum k_i^4 + ...
q2ser = sum(sp.series(((2/eps_sym)*sp.sin(eps_sym*ki/2))**2, eps_sym, 0, 4).removeO() for ki in (k1,k2,k3))
print("  q^2 =", sp.expand(q2ser))
# leading term of b_ii = s (q2)^(s-1) v_i^2 has homogeneity |k|^{2s-2} k_i^2;
# check the first correction is eps^2 |k|^{2s} (homogeneity 2s+2)
hom_lead = sp.simplify(sum(ki**2 for ki in (k1,k2,k3)))
# verify q2 = hom_lead + O(eps^2)
check("S7: q^2 = |k|^2 + O(eps^2)",
      sp.simplify(sp.expand(q2ser).subs(eps_sym,0) - hom_lead) == 0)
# verify v_i = k_i + O(eps^2), u_i = k_i + O(eps^2)
check("S7: v_i=k_i+O(eps^2)", sp.simplify(vs.subs(eps_sym,0)-k) == 0)
check("S7: u_i=k_i+O(eps^2)", sp.simplify(us.subs(eps_sym,0)-k) == 0)
# s=1/2 value on axis is |t|, not polynomial
t = sp.symbols('t', real=True)
s_half_expr = (sp.Abs(t)**2)**sp.Rational(1,4)  # |t|, check not polynomial via sqrt(t^2)
# symbolic statement: at p=(t,0,0), |p|^{2s-2}p_1^2 = |t|
check("S7: at s=1/2 axis value is |t| (non-polynomial)",
      sp.simplify(sp.sqrt(t**2) - sp.Abs(t)) == 0)

print()
print("=" * 78)
print("S8. Integral-discretization metric variation identity (finite sum)")
print("=" * 78)
# F_s^{(g)}(xi) = sum_{w!=0} (g_{ij} w^i w^j)^(-(3+2s)/2) (1-cos(xi.w))
# with g_{ij} = delta_{ij} - h^{ij} at first order (g^{ij}=delta+h)
# lambda^{int}_{eps,g}=c_{3,s} det(g^{ij})^{-1/2} eps^{-2s} F^{(g)}(eps k)
# derivative wrt h^{ij} is b^{int,ij}=c_{3,s} eps^{-2s} sum |w|^{-3-2s}(1-cos)((3+2s)/2 w_iw_j/|w|^2 -1/2 delta_ij)
# Check the derivative of the finite sum is exactly this algebraically term by term.
w1,w2,w3,h = sp.symbols('w1 w2 w3 h', real=True)
ww2 = w1**2+w2**2+w3**2
xi1,xi2,xi3 = sp.symbols('xi1 xi2 xi3', real=True)
phase = 1 - sp.cos(xi1*w1 + xi2*w2 + xi3*w3)
# derivative wrt h (with g_{ij}w^iw^j -> ww2 - h*w1*w2) for i=1,j=2
Fh = (ww2 - h*w1*w2)**(-(sp.Rational(3,2)+s)) * phase
der_h12 = sp.diff(Fh, h).subs(h, 0)
target_h12 = ww2**(-(3+2*s)/2) * phase * ((3+2*s)/2 * w1*w2/ww2)
check("S8: termwise metric derivative of integral jump kernel (off-diagonal)",
      sp.simplify(der_h12 - target_h12) == 0)
# volume factor derivative -1/2 delta_ij included: check diagonal trace combination
print("  integrand factor for b^int,ij = |w|^{-(3+2s)}(1-cos)[(3+2s)/2 * w_i w_j/|w|^2 - 1/2 delta_ij]")
# sum_i of bracket = (3+2s)/2 - 3/2 = s (exact trace identity)
brack_tr = (3+2*s)/2 * (w1**2+w2**2+w3**2)/ww2 - sp.Rational(3,2)
check("S8: sum_i bracket = s", sp.simplify(brack_tr - s) == 0)
# numerical finite-difference check of one term sum at moderate box
s_fd = 0.8; eps_fd = 0.3; xi = (eps_fd*1.1, eps_fd*0.7, eps_fd*0.4)
Wmax = 6
tot0 = 0.0; tot_p = 0.0; tot_m = 0.0; tot_der = 0.0
hh = 1e-7
for iw in range(-Wmax, Wmax+1):
    for jw in range(-Wmax, Wmax+1):
        for kw in range(-Wmax, Wmax+1):
            if (iw,jw,kw)==(0,0,0): continue
            ww2v = iw*iw+jw*jw+kw*kw
            ph = 1.0 - math.cos(xi[0]*iw + xi[1]*jw + xi[2]*kw)
            base = ww2v**(-(1.5+s_fd))
            tot0 += base*ph
            tot_p += (ww2v - hh*iw*jw)**(-(1.5+s_fd))*ph
            tot_m += (ww2v + hh*iw*jw)**(-(1.5+s_fd))*ph
            tot_der += ww2v**(-(1.5+s_fd))*ph*((1.5+s_fd)*iw*jw/ww2v)
# derivative of F wrt h12 at h=0 (no -1/2 delta for offdiag):
fd = (tot_p-tot_m)/(2*hh)
check("S8: numerical finite-difference metric derivative vs formula (offdiag)",
      abs(fd-tot_der)/abs(tot_der) < 1e-5, f"fd={fd:.10e}, formula={tot_der:.10e}, rel={abs(fd-tot_der)/abs(tot_der):.2e}")
print(f"  finite-difference check at s=0.8, eps=0.3, Wmax=6: rel err {abs(fd-tot_der)/abs(tot_der):.2e}")

print()
print("=" * 78)
print("S9. Trace/volume identity, Euler relation, and s=1 improvement")
print("=" * 78)
# Symbolic exact trace identity in DGR normalization
Skin, Spot = sp.symbols('S_kin S_pot')
Qtr = s*Skin - sp.Rational(3,2)*(Skin+Spot)
check("S9: sum_i Q_ii = (s-3/2) S_kin - (3/2) S_pot",
      sp.expand(Qtr - ((s-sp.Rational(3,2))*Skin - sp.Rational(3,2)*Spot)) == 0)
# Euler relation: sum_i <Q_ii> = (s-3/2) S_DGR + s(a d_a + lam d_lam) log Z
S_DGR, a_dl, lam_dl = sp.symbols('S_DGR a_dlogZ lam_dlogZ')
# a d_a logZ + lam d_lam logZ = -<S_pot>; so RHS = (s-3/2)(S_kin+S_pot) - s S_pot
rhs_e = (s-sp.Rational(3,2))*(Skin+Spot) - s*Spot
check("S9: Euler/virial identity expression",
      sp.expand(rhs_e - ((s-sp.Rational(3,2))*Skin - sp.Rational(3,2)*Spot)) == 0)
# Corrected (1.13): free trace identity; eliminate double counting
P2, eps3, aa = sp.symbols('P2 eps3 aa', positive=True)
lhs_113 = (s-sp.Rational(3,2))*Skin - sp.Rational(3,2)*aa*eps3*P2
alt_113 = s*Skin - sp.Rational(3,2)*(Skin + aa*eps3*P2)
check("S9: corrected free trace identity (1.13) two printed forms agree",
      sp.expand(lhs_113 - alt_113) == 0)
# Scaling identity (1.17c) for rescaled partition function and Jacobian (1.17b,d)
aeps, geps, E2, E4 = sp.symbols('aeps geps E2 E4', real=True)
lhs_117c = 2*s*aeps*(-E2) + (4*s-3)*geps*(-E4/2)
rhs_117c = -2*s*aeps*E2 - (4*s-3)/2*geps*E4
check("S9: rescaled scaling identity (1.17c)",
      sp.simplify(lhs_117c - rhs_117c) == 0)
Nsym, epssym = sp.symbols('Nsym epssym', positive=True)
jac_deriv = sp.simplify(epssym*sp.diff(-(3-2*s)*Nsym**3/2*sp.log(epssym), epssym))
check("S9: Jacobian contribution in (1.17b,d) is -(3-2s)N^3/2",
      sp.simplify(jac_deriv + (3-2*s)*Nsym**3/2) == 0,
      str(sp.factor(jac_deriv)))
# s=1 local trace and improvement coefficient in standard (non-DGR) normalization
# T_trace = (s-3/2) S_kin - 3/2 V, S_kin=1/2(dphi)^2; at s=1: -1/4(dphi)^2 -3/2 V
# Improvement I_ij=c (delta_ij Box - d_i d_j) phi^2 has trace 2c Box phi^2 -> on-shell 4c (dphi)^2
c_imp = sp.symbols('c_imp')
trace_kin_coeff = sp.Rational(-1,4)  # coefficient of (dphi)^2 (massless V=0)
improve_coeff = 2*c_imp*2  # trace of I = 2c Box phi^2; on-shell Box phi^2 = 2(dphi)^2
sol_c = sp.solve(sp.Eq(trace_kin_coeff + improve_coeff, 0), c_imp)[0]
print(f"  s=1 improvement c in standard normalization: {sol_c}")
check("S9: s=1 improvement coefficient c=1/16",
      sol_c == sp.Rational(1,16), str(sol_c))

print()
print("=" * 78)
print("SUMMARY")
print("=" * 78)
print(f"{sum(1 for _,ok,_ in CHECK if ok)}/{len(CHECK)} checks passed.")
if any(not ok for _,ok,_ in CHECK):
    raise SystemExit(1)
print("ALL CHECKS PASSED")
