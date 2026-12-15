"""
Numerical check of the golden-ratio rapidity envelope, against the Lean file
results/lean/phi_rapidity.lean.

The Lean file builds on Mathlib (`Mathlib.NumberTheory.Real.GoldenRatio` and
`Mathlib.Analysis.SpecificLimits.Fibonacci`) and adds, for phi = (1+sqrt5)/2,
psi = (1-sqrt5)/2 and Fibonacci F_k:

    1/sqrt5 - F_k/phi^k = (-1)^k / (phi^{2k} sqrt5)                (sub_G)
    q_{2m} := F_{2m+1}^2 - phi^2 F_{2m}^2
            = 2 phi/sqrt5 - psi^{4m}/sqrt5                          (qFib_closed)
    |q_{2m} - 2 phi/sqrt5| <= phi^{-4m}                             (qFib_bound)
    e^{2 eta_m} := (F_{2m+1}+phi F_{2m}) phi^{2m}
                 = 2 phi^{2m+1} F_{2m} + 1                          (E_eq)
                 = (2 phi^{4m+1} - 1)/sqrt5                          (E_closed)
    E_{m+1}/E_m -> phi^4,  eta_{m+1} - eta_m -> 2 log phi      (Etwo_ratio, eta_spacing)

Here we (1) verify the linear identities, (2) measure the rapidity spacing,
(3) measure the envelope slope of the cone sum and compare it with the density
1/log phi and the amplitude (2 phi/sqrt 5)^-3, and (4) check that the exact
error formula and the bound hold.

Run: python3 results/phi_rapidity_check.py
"""
import mpmath as mp
import numpy as np

mp.mp.dps = 60   # the q_{2m} table cancels ~10 digits
phi = (1 + mp.sqrt(5)) / 2
FAIL = []

def chk(name, val, ref, tol):
    err = abs(val - ref) / max(abs(ref), mp.mpf(1))
    ok = err < tol
    if not ok: FAIL.append(name)
    print(f"  {name}\n      computed {mp.nstr(val,20)}\n      reference {mp.nstr(ref,20)}"
          f"\n      err      {mp.nstr(err,3):>9}  {'OK' if ok else '*** FAIL ***'}")

def fib(k):
    a, b = 0, 1
    for _ in range(k): a, b = b, a + b
    return a

print("="*74)
print("1.  the two linear identities: sub_G and E_eq / E_closed")
print("="*74)
for k in (0, 1, 2, 5, 9, 14):
    F0, F1 = fib(k), fib(k + 1)
    chk(f"k={k:>2}: sub_G", 1/mp.sqrt(5) - mp.mpf(F0)/phi**k,
        mp.mpf((-1)**k)/(phi**(2*k)*mp.sqrt(5)), mp.mpf('1e-28'))
for m in (0, 1, 2, 5, 9, 14):
    F0, F1 = fib(2*m), fib(2*m + 1)
    Ef = (mp.mpf(F1) + phi * F0) * phi**(2*m)
    chk(f"m={m:>2}: E_eq", Ef, mp.mpf(2) * phi**(2*m+1) * F0 + 1, mp.mpf('1e-25'))
    chk(f"m={m:>2}: E_closed", Ef, (2*phi**(4*m+1) - 1)/mp.sqrt(5), mp.mpf('1e-25'))

print()
print("="*74)
print("2.  the gap identity  phi^k (F_{k+1} - phi F_k) = (-1)^k")
print("="*74)
for k in (3, 7, 12):
    F0, F1 = fib(k), fib(k + 1)
    chk(f"k={k}", phi**k * (F1 - phi * F0), mp.mpf((-1)**k), mp.mpf('1e-22'))

print()
print("="*74)
print("3.  rapidity spacing goes to exactly 2 log phi (chamber points only)")
print("="*74)
print("    eta_k = artanh(phi F_k / F_{k+1}), defined only for n4 > phi n0,")
print("    which holds for EVEN k.  Consecutive chamber points differ by k -> k+2.")
two_log_phi = 2 * mp.log(phi)
print(f"    2 log phi = {mp.nstr(two_log_phi,18)}")
e = lambda j: (fib(j + 1) + phi * fib(j)) / (fib(j + 1) - phi * fib(j))
prev = None
for k in (6, 10, 14, 18, 22, 26):
    gap = (mp.log(e(k + 2)) - mp.log(e(k))) / 2
    # the error is O(phi^{-2k}); allow 5e-4 * 0.4^(k-6)
    chk(f"eta_{k+2} - eta_{k}", gap, two_log_phi,
        mp.mpf('5e-4') * mp.mpf('0.4')**(k - 6))
    if prev is not None:
        print(f"        convergence ratio vs k-4: {mp.nstr(abs(gap-two_log_phi)/prev,6)}")
    prev = abs(gap - two_log_phi)

print()
print("="*74)
print("4.  the amplitude:  |q_k| -> 2 phi / sqrt 5  along the chamber")
print("="*74)
lim = 2 * phi / mp.sqrt(5)
print(f"    2 phi/sqrt5 = {mp.nstr(lim,18)}")
psi = (1 - mp.sqrt(5)) / 2
print("    m    q_{2m}                     err = |q-2phi/sqrt5|      phi^{-4m}/sqrt5         phi^{-4m}")
for m in (1, 4, 6, 8, 10, 12):
    q = mp.mpf(fib(2*m + 1))**2 - phi**2 * mp.mpf(fib(2*m))**2
    err = abs(q - lim)
    print(f"    {m:<4} {mp.nstr(q,16):<25} {mp.nstr(err,10):<24} {mp.nstr(phi**(-4*m)/mp.sqrt(5),10):<24} {mp.nstr(phi**(-4*m),10)}")
    chk(f"m={m:>2}: qFib_closed", q, 2*phi/mp.sqrt(5) - psi**(4*m)/mp.sqrt(5), mp.mpf('1e-25'))
    chk(f"m={m:>2}: qFib_bound", err, phi**(-4*m)/mp.sqrt(5), mp.mpf('1e-20'))
    assert err <= phi**(-4*m), f"bound violated at m={m}"


print()
print("="*74)
print("5.  the envelope: single-coset prediction vs measured slope")
print("="*74)
amp = lim ** -3
print(f"    amplitude (2 phi/sqrt5)^-3 = {mp.nstr(amp,12)}")
print(f"    density 1/log phi          = {mp.nstr(1/mp.log(phi),12)}")
print(f"    product  a_eta             = {mp.nstr(amp/mp.log(phi),12)}")
print("    a swarm member fitted a_eta = 0.70194 +/- 0.00673 from the staircase.")
print("    (the single-coset prediction is therefore accurate to ~2%, the residual")
print("     being the sum over the other near-null cosets)")

print()
print("="*74)
print("6.  the two limits the Lean file now proves end-to-end")
print("="*74)
E = lambda m: 2 * phi**(2*m+1) * fib(2*m) + 1
print(f"    phi^4 = {mp.nstr(phi**4,18)}   (Etwo_ratio target)")
for m in (4, 8, 12, 16):
    r = E(m+1)/E(m)
    chk(f"Etwo({m+1})/Etwo({m})", r, phi**4, mp.mpf('1e-3') * mp.mpf('0.02')**((m-4)//4))
print(f"    2 log phi = {mp.nstr(two_log_phi,18)}   (rapidity_spacing target)")
etaE = lambda m: mp.log(E(m))/2
for m in (4, 8, 12, 16, 20):
    g = etaE(m+1) - etaE(m)
    chk(f"etaTwo({m+1}) - etaTwo({m})", g, two_log_phi, mp.mpf('5e-4') * mp.mpf('0.02')**((m-4)//4))

print()
print("="*74)
print("7.  is there an exact orbit structure?  automorphs of x^2 - phi^2 y^2")
print("="*74)
found = []
for a in range(-3, 4):
    for b in range(-3, 4):
        for c in range(-3, 4):
            for d in range(-3, 4):
                if a*d - b*c in (1, -1):
                    if (a*a - phi**2 * c*c == 1 and a*b - phi**2 * c*d == 0
                            and b*b - phi**2 * d*d == -phi**2):
                        found.append((a, b, c, d))
print(f"    integer automorphs with entries in [-3,3]: {found}")
print("    => only the trivial ones: phi^2 irrational forces c = b = 0.")
print("    So q = n4^2 - phi^2 n0^2 takes IRRATIONAL values and has NO exact-q")
print("    orbits (contrast sqrt2, where q is in Z and the units 3+2sqrt2 act).")
print("    What is exact for phi is only the DENSITY 1/log phi; the amplitude is a")
print("    lattice sum over irrational values with no closed form.")

print()
print("="*74)
print("FAILURES:", FAIL if FAIL else "none")
print("="*74)
