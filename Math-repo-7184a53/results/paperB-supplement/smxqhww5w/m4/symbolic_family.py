#!/usr/bin/env python3
"""Symbolic verification of the polynomial identities for L_p = U + <16p>, p = 5 mod 8."""
import sympy as sp

p = sp.symbols('p', positive=True)
s = (5*p - 1)/8
G = sp.Matrix([[0, 1, 0], [1, 0, 0], [0, 0, 16*p]])
M = sp.Matrix([[p, -8, 16*p],
               [-8*s**2, 40*s + 5, -80*p*s],
               [s, -5, 16*s + 1]])
v = sp.Matrix([0, 0, 1])

assert sp.simplify(M.T*G*M - G) == sp.zeros(3)
assert sp.simplify(M.det() - 1) == 0
w = sp.simplify(M*v)
assert sp.simplify((w.T*G*w)[0] - 16*p) == 0
c = sp.simplify(16*s + 1)
assert sp.simplify(c - (10*p - 1)) == 0
diff = sp.simplify(w - c*v)
assert diff[0] == 16*p and diff[2] == 0
assert sp.simplify(diff[1] + 80*p*s) == 0
x = v/(16*p)
assert sp.simplify((x.T*G*x)[0]/2 - 1/(32*p)) == 0
print("symbolic identities for M_p, G_p, c=10p-1, q(x)=1/(32p): OK")
print("M_p =", M)
print("det M_p =", sp.factor(M.det()))
print("M_p v =", w.T)
