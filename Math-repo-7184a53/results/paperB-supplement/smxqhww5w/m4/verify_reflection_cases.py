#!/usr/bin/env python3
"""Finite checks of the reflection lemma for p = 5 (mod 8).

Part A: necessary congruence conditions T*k = 8p*xi^2, gcd(T,k)=1, k | T-1 (T>0)
        or k | T+1 (T<0); check that u = 1 -+ 2T mod 16p lying in Q_p forces u = +-1.
Part B: direct search over primitive w = a e + b f + xi v with |a|,|b| <= B, |xi| <= C.
"""
import math
from math import gcd

def unitary_divisors(m):
    fac = {}
    x = m
    d = 2
    while d*d <= x:
        while x % d == 0:
            fac[d] = fac.get(d, 0) + 1
            x //= d
        d += 1 if d == 2 else 2
    if x > 1:
        fac[x] = fac.get(x, 0) + 1
    ds = [1]
    for q, e in fac.items():
        ds = [a*(q**e) for a in ds] + ds
    return ds

def Q_of(p):
    return set(u for u in range(16*p) if gcd(u, 16*p) == 1 and (u*u - 1) % (32*p) == 0)

def check_congruence(p, C=25):
    Q = Q_of(p)
    for xi in range(1, C+1):
        m = 8*p*xi*xi
        for T in unitary_divisors(m):
            k = m // T
            if (T - 1) % k == 0:          # T > 0 case
                u = (1 - 2*T) % (16*p)
                if u in Q:
                    assert u in (1, 16*p - 1), (p, xi, T, k, u)
            if (T + 1) % k == 0:          # T < 0 case, T'=T
                u = (1 + 2*T) % (16*p)
                if u in Q:
                    assert u in (1, 16*p - 1), (p, xi, T, k, u)

def check_direct(p, B=100, C=20):
    for xi in range(-C, C+1):
        for a in range(-B, B+1):
            for b in range(-B, B+1):
                if a == 0 and b == 0 and xi == 0:
                    continue
                k = a*b + 8*p*xi*xi
                if k == 0:
                    continue
                dv = gcd(gcd(abs(a), abs(b)), abs(16*p*xi))
                if dv % abs(k) != 0:
                    continue
                u = (1 - (16*p*xi*xi)//k) % (16*p)
                assert u in (1, 16*p - 1), (p, a, b, xi, k, u)

if __name__ == "__main__":
    for p in [5, 13, 29, 37, 53, 61]:
        assert p % 8 == 5
        check_congruence(p, C=25)
        check_direct(p, B=80, C=15)
        print(f"p={p}: congruence cases and direct search OK; Q={sorted(Q_of(p))}")
