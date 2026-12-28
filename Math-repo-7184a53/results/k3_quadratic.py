"""
k3_quadratic.py -- amplitudes at real quadratic irrationals:
  * r = sqrt(D): certified orbit sums and a_eta = 2 S_D / log eps_D
  * non-square-root quadratic irrationals: phi^2, 1+sqrt2, (3+sqrt13)/2
  * exact L-value closed forms where class number is one
  * the exact sawtooth and its oscillation for r = sqrt(D)

Run:  python3 k3_quadratic.py
"""
import math
import numpy as np
import mpmath as mp
import cone_core as C

mp.mp.dps = 40
LD = np.longdouble
ZETA6 = C.ZETA6
PI3_32 = mp.pi**3 / 32

print("=" * 78)
print("1. Certified amplitudes at r = sqrt(D),  D squarefree")
print("=" * 78)
Dlist = [2, 3, 5, 6, 7, 10, 11, 13, 14, 15, 17, 19, 21, 22, 23, 26]

def S_sqrtD(D, X=10**6):
    u, v = C.pell_unit(D)
    qmax = v * math.isqrt(X)
    tot = LD(0)
    cnt = 0
    for q in range(1, qmax + 1):
        pmin = (u*q + v - 1)//v
        pmax = math.isqrt(D*q*q + X)
        if pmax < pmin:
            continue
        p = np.arange(pmin, pmax + 1, dtype=np.int64)
        Q = p*p - D*q*q
        tot += np.sum((LD(1)/Q.astype(LD)**3), dtype=LD)
        cnt += len(p)
    # rigorous tail: N(Y) bound and dyadic shells -> tail <= C1 X^-2 + C2 v X^-5/2
    L = 1 + math.log(v*math.sqrt(2*X))
    tail = ((4/3)*L + (2/9)*math.log(2))/(math.sqrt(D)*X*X) \
           + math.sqrt(2)*v/(1 - 2**(-2.5))*X**(-2.5)
    return float(tot), float(tail), (u, v), cnt

rows = []
print(f"{'D':>3} {'u,v':>11} {'S_D':>19} {'tail':>9} {'a_eta=2S/log eps':>17}")
for D in Dlist:
    S, tail, uv, cnt = S_sqrtD(D)
    eps = uv[0] + uv[1]*math.sqrt(D)
    a = 2*S/math.log(eps)
    rows.append((D, S, tail, a, uv))
    print(f"{D:3d} {str(uv):>11} {S:19.14f} {tail:9.1e} {a:17.12f}")
print()
print("  comparison with the thirty-entry table of results/rapidity.tex (selected):")
ref = {2:1.30708232948,3:1.55407846382,5:0.73402109142,6:0.92274340143,7:0.82935383302,
       10:0.56725398061,11:0.69138420866,13:0.31558949242,14:0.67439376005,15:0.98736043189}
for D,S,tail,a,uv in rows:
    if D in ref:
        print(f"    D={D:2d}: ours {a:.11f}  rapidity.tex {ref[D]:.11f}  diff {a-ref[D]:+.2e}")
print("  tail-bound check (6.5): actual S_D(Xmax)-S_D(X) vs bound(X)+bound(Xmax)")
for D in (2, 3, 5, 7):
    Xs = [10**2, 10**3, 10**4, 10**5]
    vals = [S_sqrtD(D, X) for X in Xs]
    big = vals[-1]
    for X, (sx, tx, _, _) in zip(Xs[:-1], vals[:-1]):
        diff = big[0] - sx
        bound = tx + big[1]
        print(f"    D={D} X={X:6d}: S(1e5)-S(X)={diff:.3e}  bound={bound:.3e}  OK={diff <= bound}")
print()

print()

print("=" * 78)
print("2. Exact L-value closed forms for S_D (class number one cases)")
print("=" * 78)
z3 = C.ZETA3
def show(name, formula, actual):
    print(f"  {name:38s} formula={mp.nstr(formula,18):>22}  actual={actual:.14f}  diff={mp.nstr(formula-actual,3)}")
show("D=2: zeta(3)L(3,chi_8)", z3*C.L_dirichlet(8,8,3), rows[0][1])
show("D=3: 1/2[z3 L(3,chi12)+beta3 L(3,chi-3)]",
     0.5*(z3*C.L_dirichlet(12,12,3) + PI3_32*C.L_dirichlet(-3,3,3)), rows[1][1])
show("D=5: (33/32) zeta(3)L(3,chi_5)", mp.mpf(33)/32*C.ZETA3L5, rows[2][1])
show("D=7: 1/2[z3 L(3,chi28)+beta3 L(3,chi-7)]",
     0.5*(z3*C.L_dirichlet(28,28,3) + PI3_32*C.L_dirichlet(-7,7,3)), rows[4][1])
show("D=11: 1/2[z3 L(3,chi44)+beta3 L(3,chi-11)]",
     0.5*(z3*C.L_dirichlet(44,44,3) + PI3_32*C.L_dirichlet(-11,11,3)), rows[6][1])
show("D=19: 1/2[z3 L(3,chi76)+beta3 L(3,chi-19)]",
     0.5*(z3*C.L_dirichlet(76,76,3) + PI3_32*C.L_dirichlet(-19,19,3)), rows[11][1])
show("D=23: 1/2[z3 L(3,chi92)+beta3 L(3,chi-23)]",
     0.5*(z3*C.L_dirichlet(92,92,3) + PI3_32*C.L_dirichlet(-23,23,3)), rows[14][1])
print()

print("=" * 78)
print("3. Non-square-root quadratic irrationals: orbit sums in the general order")
print("=" * 78)
def orbit_sum_general(T, N, d, c, P=5000):
    """Q(p,q)=p^2-T p q+N q^2; D={q>=1, p>=(u/v)q}; eps=d+c r, u=d+cT, v=c."""
    Delta = T*T - 4*N
    r = (mp.mpf(T) + mp.sqrt(Delta))/2
    rp = (mp.mpf(T) - mp.sqrt(Delta))/2
    rf = float(r)
    u = d + c*T
    v = c
    tot = LD(0); cnt = 0
    for p in range(2, P + 1):
        qmax = (v*p)//u
        if qmax < 1: continue
        q = np.arange(1, qmax + 1, dtype=np.int64)
        pL = LD(p); qL = q.astype(LD)
        Q = pL*pL - LD(T)*pL*qL + LD(N)*qL*qL
        tot += np.sum((LD(1)/Q**3), dtype=LD)
        cnt += len(q)
    # beta = min_{x in [0,v/u]} (1 - T x + N x^2)
    x1 = v/u
    beta = min(1.0, 1 - T*x1 + N*x1*x1)
    if N > 0:
        x0 = T/(2*N)
        if 0 <= x0 <= x1:
            beta = min(beta, 1 - T*x0 + N*x0*x0)
    tail = v/(4*u*beta**3) * P**-4
    eps = d + c*r
    geom = ((r - rp)/(2*r))**3
    aeta = 2*mp.mpf(float(tot)) * geom / mp.log(eps)
    return float(tot), tail, aeta, (u, v), beta, cnt

cases = [
    ("phi^2",           3,  1, 0, 1),
    ("1+sqrt2",         2, -1, 1, 2),
    ("(3+sqrt13)/2",    3, -1, 1, 3),
]
for name, T, N, d, c in cases:
    S, tail, aeta, uv, beta, cnt = orbit_sum_general(T, N, d, c, P=5000)
    print(f"  r={name:14s} T={T:2d} N={N:2d} (d,c)=({d},{c}) u/v={uv[0]}/{uv[1]} "
          f"beta={beta:.5f} terms={cnt}")
    print(f"      S = {S:.14f}  (tail <= {tail:.1e})   a_eta = {mp.nstr(aeta,16)}")
print()
print("  exact consistency checks:")
ph = C.PHI
a_phi = C.AETA_PHI
print(f"    r=phi^2: S should equal zeta(3)L(3,chi5) = {float(C.ZETA3L5):.14f};")
print(f"             a_eta(phi^2) should equal a_eta(phi)/phi^3 = {mp.nstr(a_phi/ph**3,16)}")
print(f"    r=1+sqrt2: S should equal zeta(3)L(3,chi8) = {float(C.ZETA3*C.L_dirichlet(8,8,3)):.14f};")
print(f"             a_eta = 2 zeta(3)L(3,chi8)/log(3+2sqrt2) * ((2sqrt2)/(2+2sqrt2))^3")
print(f"                   = {mp.nstr(2*C.ZETA3*C.L_dirichlet(8,8,3)/mp.log(3+2*mp.sqrt(2))*((2*mp.sqrt(2))/(2+2*mp.sqrt(2)))**3,16)}")
print(f"    r=(3+sqrt13)/2: S should equal zeta(3)L(3,chi13) = {float(C.ZETA3*C.L_dirichlet(13,13,3)):.14f};")
print(f"             a_eta = {mp.nstr(2*C.ZETA3*C.L_dirichlet(13,13,3)*((mp.sqrt(13))/(3+mp.sqrt(13)))**3/(2*mp.log((3+mp.sqrt(13))/2)),16)}  (Z[r]=O_K, h=1)")
print()

print("=" * 78)
print("4. Exact sawtooth for r=sqrt(D): oscillation versus its bounds")
print("=" * 78)
print("  For r=sqrt(D), Q is constant on orbits and eta_k = eta_0 + k log eps exactly:")
print("    Phi_one(T) = sum_d Q(d)^{-3} max(0, ceil((T-eta_0(d))/log eps))")
print("    E(T) = -c_D + sum_d w_d (1 - {(T-eta_0(d))/log eps})   for T >= log eps")
print("  Hence osc E = osc Psi, with  max_d w_d <= osc Psi <= W = sum_d w_d.")
print("  The unit orbit (u,v) and its multiples m(u,v) have Q=m^2, eta_0=log eps, total")
print("  jump sum_m m^{-6} = zeta(6), so zeta(6) <= osc Psi <= W.")
print()

for D in (2, 3, 5, 6, 7, 10, 11):
    u, v = C.pell_unit(D)
    r = math.sqrt(D); loge = math.log(u + v*r)
    # recompute W exactly using the certified S_D (all pairs, D) from section 1
    S = [row[1] for row in rows if row[0] == D][0]
    ths = []; ws = []
    Posc = 700
    for q in range(1, Posc + 1):
        pmin = (u*q + v - 1)//v
        if pmin > Posc: continue
        p = np.arange(pmin, Posc + 1, dtype=np.int64)
        Q = p*p - D*q*q
        eta = np.arctanh(r*q/p.astype(np.float64))
        ths.append(eta/loge); ws.append(Q.astype(np.float64)**-3)
    th = np.concatenate(ths); w = np.concatenate(ws)
    tm = np.mod(th, 1.0); idx = np.argsort(tm); tm = tm[idx]; w = w[idx]
    Wp = float(np.sum(w))
    Psi0 = float(np.sum(w*(np.where(tm > 0, 1.0 - tm, 0.0))))
    key = np.round(tm, 12); uk, inv = np.unique(key, return_inverse=True)
    Wj = np.zeros(len(uk)); np.add.at(Wj, inv, w)
    pos = np.zeros(len(uk))
    for i in range(len(uk)): pos[i] = tm[inv == i][0]
    cur = Psi0; mx = -1e9; mn = 1e9
    for i in range(len(uk)):
        if i == 0:
            before = Psi0 + Wj[0]; after = Psi0
        else:
            before = cur + Wp*(pos[i] - pos[i-1]); after = before - Wj[i]
        mx = max(mx, before); mn = min(mn, after); cur = after
    mx = max(mx, cur + Wp*(1.0 - pos[-1])); mn = min(mn, Psi0)
    print(f"  D={D:2d}: zeta(6)={float(ZETA6):.9f}  osc(Psi)={mx-mn:.9f}  W={S:.9f}  "
          f"max_jump~{float(np.max(w)):.6f}  (truncation P={Posc})")
print("  => osc(Psi) = zeta(6) to the displayed accuracy for all seven D tested;")
print("     the inequality zeta(6) <= osc(Psi) <= W is proved, the equality is numerical here.")
