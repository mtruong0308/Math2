"""
Symbolic moments of the Steinhaus series  Z_sigma = sum_p p^{-sigma} e^{i theta_p}.

Exact generating function (product over primes, independent uniform phases):
     sum_{k>=0} E|Z_sigma|^{2k} u^k/(k!)^2 = prod_p I_0(2 sqrt(u) p^{-sigma})
where I_0 is the modified Bessel function.  Equivalently, with
     log I_0(2 sqrt(u)) = sum_{j>=1} c_j u^j      (c_1=1, c_2=-1/4, c_3=1/9, ...),
     E|Z_sigma|^{2k} = (k!)^2 [u^k] exp( sum_{j=1}^k c_j P(2 j sigma) u^j ).
"""
import sympy as sp

def c_coeffs(kmax=8):
    u = sp.Symbol('u')
    I0 = sum(u**m / sp.factorial(m)**2 for m in range(kmax+1))
    lg = sp.series(sp.log(I0), u, 0, kmax+1).removeO()
    return {j: sp.Rational(sp.expand(lg).coeff(u, j)) for j in range(1, kmax+1)}

def moments(kmax=6):
    cs = c_coeffs(kmax)
    u = sp.Symbol('u')
    P = {j: sp.Symbol(f"P{2*j}") for j in range(1, kmax+1)}
    arg = sum(cs[j] * P[j] * u**j for j in range(1, kmax+1))
    ser = sp.series(sp.exp(arg), u, 0, kmax+1).removeO()
    out = {}
    for k in range(1, kmax+1):
        out[k] = sp.expand(sp.factorial(k)**2 * sp.expand(ser).coeff(u, k))
    return out, cs

if __name__ == "__main__":
    m, cs = moments(6)
    print("c_j = [u^j] log I_0(2 sqrt u):", [str(cs[j]) for j in range(1, 7)])
    for k in range(1, 7):
        print(f"E|Z|^{{2*k}} = {sp.factor(m[k])}")
    P2, P4, P6 = sp.symbols("P2 P4 P6")
    print()
    print("k=1 matches P(2s):        ", m[1] == P2)
    print("k=2 matches 2P2^2 - P4:   ", sp.expand(m[2] - (2*P2**2 - P4)) == 0)
    print("k=3 matches 6P2^3-9P2P4+4P6:", sp.expand(m[3] - (6*P2**3 - 9*P2*P4 + 4*P6)) == 0)
