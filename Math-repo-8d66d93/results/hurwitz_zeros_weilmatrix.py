#!/usr/bin/env python3
"""
The finite truncated Weil form (Bombieri's form) and its lowest eigenvalues.

For test functions g on [-T,T] (in u = log x) put ghat(rho) = int g(u) e^{rho u} du and

    Q(g) = sum_rho ghat(rho) * conj( ghat(1 - conj(rho)) ) ,      M[k,l] = Q(phi_k, phi_l) ,

with {phi_k} an orthonormal basis of L^2([-T,T]).  On the critical line 1-conj(rho) = rho,
so each zero contributes a rank-one PSD term and M >= 0.  A zero off the line pairs two
different points and can make M indefinite.  Bombieri's theorem: for a large enough
truncation, the number of negative eigenvalues of M is one half of the number of zeros
that fail RH.

This script computes M for (a) the true zeros and (b) zeros with k conjugate pairs moved
off the line, for several basis sizes, and tabulates the count of negative eigenvalues.

Run: python3 hurwitz_zeros_weilmatrix.py
"""
import numpy as np

trapz = getattr(np, 'trapezoid', None) or np.trapz
HERE = __import__('os').path.dirname(__import__('os').path.abspath(__file__))

GAM = np.load(HERE + '/.pulse_gammas.npy')
GAM = GAM[GAM <= 200.0]
print("zeros used: %d, up to gamma = %.2f" % (len(GAM), GAM.max()))

T, NU = 1.0, 1201
u = np.linspace(-T, T, NU)

def basis(NB):
    """phi_k(u) = sin(k pi (u+T)/(2T)) on [-T,T].  These are exactly orthonormal:
    int_{-T}^{T} phi_k phi_l du = delta_kl (verified on the grid below).  An earlier version
    multiplied by sqrt(w) before the Gram eigen-decomposition and never undid it, which scaled
    every entry by du^2; the eigenvalue *counts* used here are invariant under that scaling and
    under an orthogonal mixing, so the conclusions below did not depend on it."""
    A = np.array([np.sin(np.pi*k*(u+T)/(2*T)) for k in range(1, NB+1)]).T
    w = np.ones(NU); w[0] = w[-1] = 0.5; w *= (u[1]-u[0])
    G = A.T @ (A*w[:, None])
    dev = np.abs(G - np.eye(NB)).max()
    assert dev < 1e-10, "sine basis not orthonormal on the grid: %.1e" % dev
    return A, NB

def matrix(Phi, rhos):
    def ghat(r):
        return trapz(Phi*np.exp(r*u)[:, None], u, axis=0)
    V = np.array([ghat(r) for r in rhos])
    Vr = np.array([ghat(1 - np.conj(r)) for r in rhos])
    M = V.T @ Vr.conj()
    return 0.5*(M + M.conj().T)

def zero_sets(k):
    """k pairs moved from 0.5 +- i gamma to the quartet 0.6 +- i gamma, 0.4 +- i gamma"""
    out = []
    for j, g in enumerate(GAM):
        if j < k:
            out += [0.6 + 1j*g, 0.4 + 1j*g, 0.6 - 1j*g, 0.4 - 1j*g]
        else:
            out += [0.5 + 1j*g, 0.5 - 1j*g]
    return np.array(out)

print("\n(a) true zeros, all on the line:")
for NB in (8, 16, 24):
    Phi, nk = basis(NB)
    ev = np.linalg.eigvalsh(matrix(Phi, zero_sets(0)))
    print("   basis %2d: smallest eigenvalue %+.2e, negative count %d"
          % (nk, ev[0], int((ev < -1e-10*abs(ev).max()).sum())))

print("\n(b) k conjugate pairs moved off the line (4k zeros fail RH);"
      " Bombieri predicts 2k negative eigenvalues")
print("   %-6s %-8s %-8s %-8s %-8s" % ("basis", "k=1", "k=2", "k=3", "k=4"))
for NB in (8, 12, 16, 20, 24, 32):
    Phi, nk = basis(NB)
    row = []
    for k in (1, 2, 3, 4):
        ev = np.linalg.eigvalsh(matrix(Phi, zero_sets(k)))
        row.append(int((ev < -1e-10*abs(ev).max()).sum()))
    print("   %-6d %-8d %-8d %-8d %-8d" % (nk, *row))
print("\n   predicted:  2        4        6        8")
