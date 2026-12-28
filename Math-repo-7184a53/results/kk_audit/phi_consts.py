import mpmath as mp
mp.mp.dps = 40
phi = (1+mp.sqrt(5))/2
# L(3, chi_5), chi_5 = Legendre symbol mod 5
def chi5(n):
    r = n % 5
    return {0:0,1:1,2:-1,3:-1,4:1}[r]
L3 = mp.fsum([mp.mpf(chi5(n))/mp.mpf(n)**3 for n in range(1, 200001)])
# accelerate tail: periodic character -> use Hurwitz zeta
L3h = mp.mpf(5)**(-3) * mp.fsum([chi5(a)*mp.zeta(3, mp.mpf(a)/5) for a in (1,2,3,4)])
print("L(3,chi5) series", mp.nstr(L3,20))
print("L(3,chi5) Hurwitz", mp.nstr(L3h,30))
z3 = mp.zeta(3)
print("zeta(3)L", mp.nstr(z3*L3h,30))
A = 5*mp.sqrt(5)/(8*phi**3)
print("5sqrt5/(8phi^3)", mp.nstr(A,30))
print("A*zeta3*L3", mp.nstr(A*z3*L3h,30))
print("a_eta = A*zeta3*L3/log phi", mp.nstr(A*z3*L3h/mp.log(phi),30))
print("5sqrt5/8", mp.nstr(5*mp.sqrt(5)/8,30))
print("5sqrt5/8*zeta3*L3", mp.nstr(5*mp.sqrt(5)/8*z3*L3h,30))
print("(2phi/sqrt5)^-3", mp.nstr((2*phi/mp.sqrt(5))**(-3),30))
print("amp/logphi", mp.nstr((2*phi/mp.sqrt(5))**(-3)/mp.log(phi),30))
print("zeta(6)", mp.nstr(mp.zeta(6),30))
print("5sqrt5/(2phi^3 logphi)", mp.nstr(5*mp.sqrt(5)/(2*phi**3*mp.log(phi)),30))
print("ratio", mp.nstr( (5*mp.sqrt(5)/(2*phi**3*mp.log(phi))) / (A*z3*L3h/mp.log(phi)), 30))
