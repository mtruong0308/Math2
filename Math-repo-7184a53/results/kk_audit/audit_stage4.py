import mpmath as mp
import numpy as np
mp.mp.dps = 30
pi = mp.pi

print("="*70); print("1. coth/cot with Euler-Maclaurin tail via mp.nsum"); print("="*70)
for (L, A) in [(mp.mpf('1.1'), mp.mpf('0.25')), (mp.mpf('0.7'), mp.mpf('4'))]:
    lhs = (L/(2*mp.sqrt(A)))*mp.coth(L*mp.sqrt(A)/2)
    rhs = 1/A + 2*mp.nsum(lambda n: 1/(A+(2*pi*n/L)**2), [1, mp.inf])
    print(f"  L={mp.nstr(L,4)} A={mp.nstr(A,4)}: err {mp.nstr(abs(lhs-rhs)/abs(lhs),3)}")
for (L0, A) in [(mp.mpf('0.8'), mp.mpf('0.25')), (mp.mpf('1.3'), mp.mpf('4'))]:
    # avoid poles: A != (2 pi n/L0)^2
    lhs = (L0/(2*mp.sqrt(A)))*mp.cot(L0*mp.sqrt(A)/2)
    rhs = 1/A + 2*mp.nsum(lambda n: 1/(A-(2*pi*n/L0)**2), [1, mp.inf])
    print(f"  L0={mp.nstr(L0,4)} A={mp.nstr(A,4)}: err {mp.nstr(abs(lhs-rhs)/abs(lhs),3)}")

print("\n"+"="*70); print("3. sqrt2 orbit amplitude A = sum_orbits q^{-3}"); print("="*70)
# representatives 1 <= n4 + n0 sqrt2 < eps^2 = 3+2sqrt2, with n4^2-2n0^2 > 0 (chamber)
s2 = mp.sqrt(2); eps2 = 3 + 2*s2
A = mp.mpf(0); cnt = 0
N = 60
for n0 in range(-N, N+1):
    for n4 in range(-3*N, 3*N+1):
        if n0 == 0 and n4 <= 0: continue
        q = mp.mpf(n4)**2 - 2*mp.mpf(n0)**2
        if q <= 0: continue
        x = n4 + n0*s2
        if 1 <= x < eps2:
            A += 1/q**3; cnt += 1
print("  reps:", cnt, " A =", mp.nstr(A,16), " A/log(1+sqrt2) =", mp.nstr(A/mp.log(1+s2),16), " (note A=1.15202784, a=1.307082)")
# check all chamber points up to n0<=30 are represented: count orbits
cnt_ch = sum(1 for n0 in range(-40,41) for n4 in range(1, 4*40+1) if n4*n4-2*n0*n0>0 and n4>0)
print("  chamber points |n0|<=40,n4<=160:", cnt_ch)

print("\n"+"="*70); print("4. density of rho/k on imaginary axis, more zeros"); print("="*70)
zeros = [mp.im(mp.zetazero(j)) for j in range(1, 801)]
for t in (0.0, 1.0, 2.5, 5.0):
    best = (mp.inf, None)
    for k in range(1, 2001):
        # gamma close to k*t: use nearest zeros
        for g in zeros:
            d = abs(g/k - t)
            if d < best[0]: best = (d, (k,g))
    print(f"  t={t}: min over k<=2000, zeros<=800: |gamma/k - t| = {mp.nstr(best[0],5)} at k={best[1][0]}, gamma={mp.nstr(best[1][1],8)}")
