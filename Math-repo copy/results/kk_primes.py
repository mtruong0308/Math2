"""
Summing the KK tower over the primes.

Full lattice:  Sum_{k in Z} -> Poisson -> winding sum -> Epstein  sum' |wL|^{-D}
               = 2 zeta(D)/L^D for one compact circle.
Prime tower:   Sum_{k in Z, |k| prime} -> NO Poisson (not a lattice) ->
               sum'_{|w| prime} |wL|^{-D} = 2 P(D)/L^D,  P = prime zeta.
So for ONE compact circle every massless result is multiplied by P(D)/zeta(D).

Is that value the physical one?  Two regularisations, which agree in the full
theory, disagree here - that is the content of the exercise.

Run: python3 results/kk_primes.py
"""
import mpmath as mp
import numpy as np

mp.mp.dps = 30
pi = mp.pi
FAIL = []

def chk(name, val, ref, tol, rel=True):
    err = abs(val-ref)/abs(ref) if rel else abs(val-ref)
    ok = err < tol
    if not ok: FAIL.append(name)
    print(f"  {name}\n      computed  {mp.nstr(val,22)}\n      reference {mp.nstr(ref,22)}"
          f"\n      err       {mp.nstr(err,3):>10}  {'OK' if ok else '*** FAIL ***'}")
    return ok

def primes_upto(N):
    s = np.ones(N+1, dtype=bool); s[:2] = False
    for i in range(2, int(N**0.5)+1):
        if s[i]: s[i*i::i] = False
    return [int(x) for x in np.nonzero(s)[0]]

P3M = primes_upto(3_000_000)
PM  = primes_upto(200_000)

# ---- prime zeta by the Mobius/log-zeta series (valid for Re s > 1)
def mobius(N):
    spf = [0]*(N+1); sq = [False]*(N+1)
    for p in range(2, N+1):
        if spf[p] == 0:
            for q in range(p, N+1, p):
                if spf[q] == 0: spf[q] = p
                qq = q; c = 0
                while qq % p == 0: qq //= p; c += 1
                if c >= 2: sq[q] = True
    mu = [0]*(N+1)
    if N >= 1: mu[1] = 1
    for n in range(2, N+1):
        if sq[n]: mu[n] = 0; continue
        k = 0; m = n
        while m > 1: m //= spf[m]; k += 1
        mu[n] = -1 if k % 2 else 1
    return mu
MU = mobius(200)

def P_mobius(s):
    s = mp.mpf(s); tot = mp.mpf(0)
    for k in range(1, 200):
        t = mp.mpf(MU[k])*mp.log(mp.zeta(k*s))/k
        tot += t
        if k > 20 and abs(t) < mp.mpf(10)**(-mp.mp.dps-5): break
    return tot

def P_direct(s, tail=True):
    s = mp.mpf(s)
    tot = mp.fsum([mp.mpf(p)**(-s) for p in P3M])
    if tail:
        N = mp.mpf(3_000_000); tot += N**(1-s)/((s-1)*mp.log(N))
    return tot

print("="*76); print("1.  prime zeta values  P(s) = sum_p p^-s   (Mobius/log-zeta; direct cross-check)")
print("="*76)
Ps = {}
for s in (2, 3, 4, 6):
    a = P_mobius(s); Ps[s] = a
    print(f"  P({s}) = {mp.nstr(a,24)}      direct: {mp.nstr(P_direct(s),16)}")
chk("P(2) vs direct sum + PNT tail", Ps[2], P_direct(2), mp.mpf('1e-8'))

print("\n  the ratio that multiplies every massless result of the full tower:")
ratio = {}
for s in (2, 4, 6):
    ratio[s] = Ps[s]/mp.zeta(s)
    print(f"    P({s})/zeta({s}) = {mp.nstr(ratio[s],20)}")

print("\n" + "="*76)
print("2.  the prime-restricted Casimir data (one compact circle)")
print("="*76)
L = mp.mpf('1.7')
print("  the replacement is exact at the level of the lattice sum: 2 zeta(D) -> 2 P(D)")
for (p, d, full, prime) in [
    (1, 2, -pi/(6*L), -Ps[2]/(pi*L)),
    (3, 4, -pi**2/(90*L**3), -Ps[4]/(pi**2*L**3))]:
    print(f"    (p,n)=({p},1) D={d}:  full E = {mp.nstr(full,16)}   prime E = {mp.nstr(prime,16)}")
    chk(f"prime value = (P({d})/zeta({d})) x full", prime, ratio[d]*full, mp.mpf('1e-25'))

print("\n  verified independently as the m->0 limit of the MASSIVE prime-Bessel sum:")
print("    (p,n)=(1,1): E_(m) = -(m/pi) sum_p K_1(m L p)/p  ->  -P(2)/(pi L)")
for ms in ('0.05', '0.005'):
    m = mp.mpf(ms)
    e = -(m/pi)*mp.fsum([mp.besselk(1, m*L*mp.mpf(p))/mp.mpf(p) for p in P3M if p < 60/(m*L)])
    print(f"      m={ms:>6}: E_(m) = {mp.nstr(e,20)}   target {mp.nstr(-Ps[2]/(pi*L),20)}")
print("    (p,n)=(3,1): E/A_(m) = -(m^2/(2 pi^2 L)) sum_p K_2(m L p)/p^2  ->  -P(4)/(pi^2 L^3)")
for ms in ('0.05', '0.01'):
    m = mp.mpf(ms)
    e = -(m*m/(2*pi**2*L))*mp.fsum([mp.besselk(2, m*L*mp.mpf(p))/mp.mpf(p)**2 for p in P3M if p < 60/(m*L)])
    print(f"      m={ms:>6}: E/A_(m) = {mp.nstr(e,20)}   target {mp.nstr(-Ps[4]/(pi**2*L**3),20)}")

print("\n" + "="*76)
print("3.  but the massless mode sum itself has no local renormalisation")
print("="*76)
print("  full tower : (2pi/L) Sum_k k e^{-eps k} = L/(2 pi eps^2) - pi/(6L) + O(eps^2)")
print("  prime tower: (2pi/L) Sum_p p e^{-eps p} ~ (2 pi/L) / (eps^2 log(1/eps))")
print("  The local counterterm is  L/(2 pi eps^2)  -  note L, not 1/L.")
for Lv in ('1.0', '2.0'):
    LL = mp.mpf(Lv); e = mp.mpf('1e-5')
    Tp = mp.fsum([mp.mpf(p)*mp.e**(-e*mp.mpf(p)) for p in P3M])
    print(f"    L={Lv}: (2pi/L)sum_p p e^-eps p = {mp.nstr((2*pi/LL)*Tp,12)}"
          f"   vs  (1/L) scaling: x L = {mp.nstr((2*pi/LL)*Tp*LL,12)}"
          f"   vs local L/(2 pi eps^2) = {mp.nstr(LL/(2*pi*e*e),6)}")
print("\n  after subtracting the local term the remainder diverges (no finite part):")
for eps in ('1e-4', '3e-5', '1e-5'):
    e = mp.mpf(eps); LL = mp.mpf(1)
    Tp = mp.fsum([mp.mpf(p)*mp.e**(-e*mp.mpf(p)) for p in P3M])
    val = (2*pi/LL)*Tp - LL/(2*pi*e*e)
    print(f"    eps={eps:>7}: remainder = {mp.nstr(val,10)}")
print("  and (2pi/L)T_p*eps^2 -> 0 like 1/log(1/eps):")
for eps in ('1e-4', '3e-5', '1e-5'):
    e = mp.mpf(eps)
    Tp = mp.fsum([mp.mpf(p)*mp.e**(-e*mp.mpf(p)) for p in P3M])
    print(f"    eps={eps:>7}: (2pi/L)T_p*eps^2*log(1/eps) = {mp.nstr((2*pi)*Tp*e*e*mp.log(1/e),10)}")

print("\n" + "="*76)
print("4.  prime-restricted heat trace:  Theta_P(t) = 2 sum_p e^{-t p^2} ~ 2 sqrt(pi/t)/log(1/t)")
print("="*76)
for t in ('1e-3','1e-4','1e-5'):
    tt = mp.mpf(t); Lg = mp.log(1/tt)
    TP = 2*mp.fsum([mp.e**(-tt*mp.mpf(p)**2) for p in P3M])
    print(f"    t={t:>6}: Theta_P*log(1/t)/sqrt(pi/t) = {mp.nstr(TP*Lg/mp.sqrt(pi/tt),10)}   (-> 2)")

print("\n" + "="*76)
print("5.  two circles: the replacement is not multiplicative")
print("="*76)
print("  for n=2 the prime sum is over pairs, sum'_{(k0,k1) both prime}(...) - no Euler")
print("  product, no relation to P(D).  e.g. the (2,2) D=4 lattice sum restricted to")
print("  both indices prime, at beta=L=1:")
s2 = mp.fsum([mp.mpf(1)/(mp.mpf(a)**2+mp.mpf(b)**2)**2
              for a in primes_upto(4000) for b in primes_upto(4000)])
s2 *= 4
print(f"    sum'_(both prime) (i^2+j^2)^-2 = {mp.nstr(s2,16)}   (full: {mp.nstr(4*mp.zeta(2)*mp.mpf('0.9159655941772190150546'),16)})")
print("    (4 = the four sign combinations; the primes themselves are positive)")

print("\n" + "="*76); print("FAILURES:", FAIL if FAIL else "none"); print("="*76)
