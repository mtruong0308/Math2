import mpmath as mp
from math import gcd
mp.mp.dps = 30

def mobius(n):
    if n == 1: return 1
    m = n; k = 0; p = 2
    while p*p <= m:
        if m % p == 0:
            m //= p; k += 1
            if m % p == 0: return 0
            while m % p == 0: m //= p
        p += 1
    if m > 1: k += 1
    return -1 if k % 2 else 1

def ramanujan_c(m, P):
    g = gcd(m, P)
    tot = 0
    for d in range(1, g+1):
        if g % d == 0:
            tot += d * mobius(P//d)
    return tot

def fhat(xi, t):
    return mp.sqrt(mp.pi/t)*mp.exp(-mp.pi**2*xi**2/t)

t = mp.mpf('0.37')
for P in (1, 30, 210):
    lhs = mp.fsum([mp.e**(-t*n*n) for n in range(-2000,2001) if gcd(n,P)==1])
    M = 8000
    tot = mp.fsum([fhat(mp.mpf(m)/P, t)*ramanujan_c(m, P) for m in range(-M, M+1)])
    print(P, mp.nstr(lhs,20), mp.nstr(tot/(2*P),20), mp.nstr(tot/P,20), mp.nstr(tot/(2*P)/lhs,10), mp.nstr(tot/P/lhs,10))
