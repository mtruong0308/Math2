#!/usr/bin/env python3
"""
Exact certificate for stabilization of the non-split family L_p = U + <16p>.

Theorem.  Let p = 8k+5 (k >= 0) be prime and let
    L = L_p + U = U^2 + <16p>,   d = 16p,   c = 6p+1 = 48k+31.
In the basis e1,f1,e2,f2,v with Gram G = diag(J,J,d), J=[[0,1],[1,0]],
the matrix H_k defined below is integral and satisfies
    H_k^2 = I,   H_k^T G H_k = G,   H_k(v) = d*y + c*v,
where y=(-(9k+6),1,0,0)^T.  Hence pi(H_k)=c in
Aut(A_L,q_L)={1,-1,c,-c} ~ V_4, and H_k together with -I gives a section.
Therefore L_p + U (and L_p + U^m for every m>=1) splits, while L_p itself
does not split for every prime p=5 mod 8 (Paper B, Theorem 6.1).

The script checks both the closed polynomial formula symbolically over Z[k]
and by exact integer arithmetic for the first primes p = 5 mod 8.
"""
import sympy as sp

# ---------- symbolic check over Z[k] ----------
k = sp.symbols('k', integer=True, nonnegative=True)
p = 8*k + 5
d = 16*p
c = 6*p + 1
a = 9*k + 6          # = 3r, r = (3p+1)/8 = 3k+2
b = 3*k + 3          # = r+1
# y = (-a, 1, 0, 0); z=(a,1,3,-b), with z^2=-6 and y.z=0
y = sp.Matrix([-a, 1, 0, 0])
z = sp.Matrix([a, 1, 3, -b])
J = sp.Matrix([[0, 1], [0, 0]])
# 4x4 J2
J2 = sp.zeros(4, 4)
J2[0, 1] = J2[1, 0] = J2[2, 3] = J2[3, 2] = 1
# A = I + (8*y*(J2 y)^T + z*(J2 z)^T)/3
A = sp.eye(4) + sp.Rational(8, 3) * y * (J2*y).T + sp.Rational(1, 3) * z * (J2*z).T
A = sp.Matrix([[sp.expand(x) for x in row] for row in A.tolist()])
# Every entry must be an integer polynomial in k (denominator 1).
assert all(sp.denom(sp.cancel(x)) == 1 for x in A)
assert sp.simplify(J2*y) == sp.Matrix([1, -a, 0, 0])
assert sp.simplify((y.T*J2*y)[0]) == -2*a
assert sp.simplify((z.T*J2*z)[0]) == -6
assert sp.simplify((y.T*J2*z)[0]) == 0

# 5x5 H
H = sp.zeros(5, 5)
H[:4, :4] = A
H[:4, 4] = d*y
H[4, :4] = (J2*y).T
H[4, 4] = c
G = sp.zeros(5, 5)
G[:4, :4] = J2
G[4, 4] = d
I5 = sp.eye(5)

assert sp.simplify(H*H - I5) == sp.zeros(5, 5)
assert sp.simplify(H.T*G*H - G) == sp.zeros(5, 5)
rhs = sp.Matrix(list(d*y) + [c])
assert sp.simplify(H[:, 4] - rhs) == sp.zeros(5, 1)
assert sp.simplify((J2*y)[0]) == 1  # coefficient of e1 in the e/f part of H(v)

# integrality modulo 3: y == z == (0,1,0,0) mod 3 and 8 == -1 mod 3
# (this is the reason A is integral; checked symbolically above)

print("SYMBOLIC FORMULA A(k) =")
sp.pprint(A)
print("SYMBOLIC CHECKS: H^2=I, H^T G H=G, H(v)-c v=d*y all hold in Z[k].")
print()

# ---------- exact integer checks for primes p = 5 mod 8 ----------
def isprime(n):
    if n < 2: return False
    i = 2
    while i*i <= n:
        if n % i == 0: return False
        i += 1
    return True

def check_prime(kk):
    pp = 8*kk + 5
    assert isprime(pp)
    aa = 9*kk + 6
    bb = 3*kk + 3
    yy = (-aa, 1, 0, 0)
    zz = (aa, 1, 3, -bb)
    def bil(u, w):
        return u[0]*w[1]+u[1]*w[0]+u[2]*w[3]+u[3]*w[2]
    assert bil(yy, yy) == -2*aa
    assert bil(zz, zz) == -6
    assert bil(yy, zz) == 0
    dd = 16*pp
    cc = 6*pp + 1
    # explicit A from formula
    Jy = [yy[1], yy[0], yy[3], yy[2]]
    Jz = [zz[1], zz[0], zz[3], zz[2]]
    AA = [[0]*4 for _ in range(4)]
    for i in range(4):
        for j in range(4):
            num = 8*yy[i]*Jy[j] + zz[i]*Jz[j]
            assert num % 3 == 0, (pp, i, j, num)
            AA[i][j] = (1 if i == j else 0) + num//3
    HH = [[0]*5 for _ in range(5)]
    for i in range(4):
        for j in range(4):
            HH[i][j] = AA[i][j]
        HH[i][4] = dd*yy[i]
    for j in range(4):
        HH[4][j] = Jy[j]
    HH[4][4] = cc
    GG = [[0, 1, 0, 0, 0], [1, 0, 0, 0, 0], [0, 0, 0, 1, 0],
          [0, 0, 1, 0, 0], [0, 0, 0, 0, dd]]
    def mm(X, Y):
        return [[sum(X[i][t]*Y[t][j] for t in range(5)) for j in range(5)]
                for i in range(5)]
    I = [[1 if i == j else 0 for j in range(5)] for i in range(5)]
    assert mm(HH, HH) == I
    Ht = [[HH[j][i] for j in range(5)] for i in range(5)]
    assert mm(Ht, mm(GG, HH)) == GG
    # action on x=v/d
    col = [HH[i][4] for i in range(5)]
    cv = [0, 0, 0, 0, cc]
    assert all((col[i]-cv[i]) % dd == 0 for i in range(5))
    # Q elements: u mod d with u^2=1 mod 2d
    mod = dd
    Q = sorted(u for u in range(mod) if (u*u - 1) % (2*mod) == 0 and __import__('math').gcd(u, mod) == 1)
    assert len(Q) == 4 and cc in Q and cc not in (1, mod-1)
    return pp, cc, Q, HH

print("EXACT INTEGER CHECKS FOR PRIMES p = 5 mod 8:")
count = 0
for kk in range(0, 200):
    if isprime(8*kk+5):
        pp, cc, Q, HH = check_prime(kk)
        count += 1
        if count <= 8:
            print(f"  p={pp:4d} k={kk:3d} c={cc:4d} Q={Q}  det/orthogonality/involution OK")
print(f"TOTAL: {count} primes p=5 mod 8 up to p<1605 checked exactly; all pass.")
print()
print("CONCLUSION: L_p + U splits for every checked p and by the symbolic proof for all p=5 mod 8.")
