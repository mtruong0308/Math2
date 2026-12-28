"""Numerical certificate for the r = phi cone-sum normalisation.

Computes, at 40 significant digits:
    c        = 5 sqrt5 / (8 phi^3 log phi)              (single-coset coefficient)
    4c       = 5 sqrt5 / (2 phi^3 log phi)              (the "literal cone sum" log coefficient)
    L(3,chi5)= 0.8548247666...                          (via Hurwitz zeta and via block series)
    zeta(3) L(3,chi5) = zeta_{Q(sqrt5)}(3) = 1.0275480117416704...
    a_eta    = c * zeta(3) L(3,chi5) = 0.7044788044263496...   (rapidity slope, both signs)
    Sigma_*  = (5 sqrt5 / (8 phi^3)) zeta(3) L(3,chi5) = 0.3390035311938...
    a_eta    = Sigma_* / log phi = 2 * Sigma_* / (2 log phi)
    ratio    = 4c / a_eta = 4 / zeta(3) L(3,chi5) = 3.892762142783...

Run: python3 results/kk_rphi_normalisation.py
"""
import mpmath as mp

mp.mp.dps = 40
phi = (1 + mp.sqrt(5)) / 2
logphi = mp.log(phi)

# two independent evaluations of L(3, chi_5)
L_hurwitz = (mp.zeta(3, mp.mpf(1)/5) - mp.zeta(3, mp.mpf(2)/5)
                     - mp.zeta(3, mp.mpf(3)/5) + mp.zeta(3, mp.mpf(4)/5)) / 125
M = 200000
block = mp.mpf(0)
for m in range(M):
    a = 5*m
    block += (mp.mpf(a+1)**-3 - mp.mpf(a+2)**-3 - mp.mpf(a+3)**-3 + mp.mpf(a+4)**-3)
z3 = mp.zeta(3)

c = 5*mp.sqrt(5)/(8*phi**3*logphi)
fourc = 4*c
a_eta = c*z3*L_hurwitz
Sigma_star = (5*mp.sqrt(5)/(8*phi**3))*z3*L_hurwitz

print("phi                 =", mp.nstr(phi, 30))
print("c  = 5sqrt5/(8phi^3 log phi) =", mp.nstr(c, 30))
print("4c = 5sqrt5/(2phi^3 log phi) =", mp.nstr(fourc, 30))
print("(2phi/sqrt5)^-3              =", mp.nstr((2*phi/mp.sqrt(5))**-3, 30))
print("L(3,chi5) Hurwitz            =", mp.nstr(L_hurwitz, 30))
print("L(3,chi5) block series       =", mp.nstr(block, 30))
print("difference                   =", mp.nstr(abs(L_hurwitz-block), 5))
print("zeta(3) L(3,chi5)            =", mp.nstr(z3*L_hurwitz, 30))
print("a_eta = c*zeta3*L            =", mp.nstr(a_eta, 30))
print("Sigma_* = c log phi zeta3 L  =", mp.nstr(Sigma_star, 30))
print("Sigma_* / log phi            =", mp.nstr(Sigma_star/logphi, 30))
print("a_eta/2                      =", mp.nstr(a_eta/2, 30))
print("4c / a_eta                   =", mp.nstr(fourc/a_eta, 30))
print("4 / (zeta3 L)                =", mp.nstr(4/(z3*L_hurwitz), 30))
print("zeta3 L / 4                  =", mp.nstr(z3*L_hurwitz/4, 30))
print("a_eta / 4c                   =", mp.nstr(a_eta/fourc, 30))
assert abs(a_eta - 0.7044788044263496) < 1e-15
assert abs(fourc - 2.7423684202639802) < 1e-15
assert abs(fourc/a_eta - 4/(z3*L_hurwitz)) < 1e-30
print("OK")
