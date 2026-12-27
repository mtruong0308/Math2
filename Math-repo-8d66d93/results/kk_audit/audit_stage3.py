import mpmath as mp
import numpy as np
from fractions import Fraction
mp.mp.dps = 30
pi = mp.pi

print("="*70); print("Lorentzian coth/cot identities (kk-lorentz.md)"); print("="*70)
for (L, A) in [(mp.mpf('1.1'), mp.mpf('0.25')), (mp.mpf('0.7'), mp.mpf('4'))]:
    lhs = (L/(2*mp.sqrt(A)))*mp.coth(L*mp.sqrt(A)/2)
    rhs = mp.fsum([1/(A+(2*pi*n/L)**2) for n in range(-2000,2001)])
    print(f"  L={mp.nstr(L,4)} A={mp.nstr(A,4)}: coth form err {mp.nstr(abs(lhs-rhs)/abs(lhs),3)}")
for (L0, A) in [(mp.mpf('0.8'), mp.mpf('0.25')), (mp.mpf('1.3'), mp.mpf('4'))]:
    lhs = (L0/(2*mp.sqrt(A)))*mp.cot(L0*mp.sqrt(A)/2)
    rhs = 1/A + mp.fsum([2/(A-(2*pi*n/L0)**2) for n in range(1,4000)])
    print(f"  L0={mp.nstr(L0,4)} A={mp.nstr(A,4)}: cot form err {mp.nstr(abs(lhs-rhs)/abs(lhs),3)}")

print("\n"+"="*70); print("Character functional equation (kk-modular.md §2)"); print("="*70)
q=5; chi={1:1,2:-1,3:-1,4:1}
def L(s): return mp.mpf(q)**(-s)*mp.fsum([mp.mpf(chi[a])*mp.zeta(s, mp.mpf(a)/q) for a in (1,2,3,4)])
def Lam(s): return (q/pi)**(s/2)*mp.gamma(s/2)*L(s)
for s in ('0.3','1.4','2.7'):
    ss=mp.mpf(s)
    print(f"  s={s}: Lam(s)={mp.nstr(Lam(ss),18)}  Lam(1-s)={mp.nstr(Lam(1-ss),18)}  diff {mp.nstr(Lam(ss)-Lam(1-ss),3)}")

print("\n"+"="*70); print("CTC checks (kk-ctc.md)"); print("="*70)
for name, r in [('1',mp.mpf(1)),('2',mp.mpf(2)),('3/2',mp.mpf('1.5')),('3/8',mp.mpf('0.375')),('2/5',mp.mpf('0.4')),('sqrt2',mp.sqrt(2)),('pi',mp.pi)]:
    # find n,m <= 60 minimizing |m r - n|
    best=None
    for n in range(1,61):
        for m in range(1,61):
            v=abs(m*r-n)
            if best is None or v<best[0]: best=(v,n,m)
    # also solve m r = n for listed pairs
    print(f"  r={name}: min|m r - n| (n,m<=60) = {mp.nstr(best[0],5)} at (n,m)={best[1:]}  ;  |m r - n| at (1,1),(1,2),(2,3),(8,3),(5,2) for r=2? ")
print("  r=2: check listed (n,m)=(1,2): |m r - n| =", mp.nstr(abs(2*2-1),5), " ; (n,m)=(2,1):", mp.nstr(abs(1*2-2),5))
print("  r=pi min at n,m<=60: 22/7 gives |7pi-22| =", mp.nstr(abs(7*pi-22),8))

print("\n"+"="*70); print("Rational r=2 indefinite lattice sum (kk-simul.md §5b claims 2^-9)"); print("="*70)
# symmetric box of (pi^2 (n4^2-4n0^2))^-3
for N in (20, 40, 80):
    tot=0.0
    for n0 in range(-N,N+1):
        for n4 in range(-N,N+1):
            q=n4*n4-4*n0*n0
            if q==0: continue
            tot += 1.0/q**3
    print(f"  box {N}: sum' (n4^2-4n0^2)^-3 = {tot:.8f}; /pi^6 = {tot/float(pi**6):.10f}; 2^-9={2**-9:.10f}; 2^-10={2**-10:.10f}")
print("  analytic: chamber(u,v>0,u=v mod4) = A^2+B^2, A=7z3/8+b3, B=7z3/8-b3; A^2+B^2 =", mp.nstr((7*mp.zeta(3)/8)**2 + (pi**3/32)**2,12))
print("  A-B = beta(3) = pi^3/32 =", mp.nstr(pi**3/32,12), "; beta(3)^2/pi^6 = 1/1024 =", mp.nstr((pi**3/32)**2/pi**6,12))
print("  full lattice with both chambers = beta(3)^2/pi^6 = 2^-10 =", 2**-10)
