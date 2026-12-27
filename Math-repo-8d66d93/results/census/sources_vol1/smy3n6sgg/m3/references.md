# References and separation of prior results from results derived here

## A. Classical / prior background used

1. **Heat-kernel asymptotics and local heat invariants on closed Riemannian manifolds.**
   - P. B. Gilkey, *Invariance Theory, the Heat Equation, and the Atiyah–Singer Index Theorem*, 2nd ed., CRC Press, 1995. Used for the diagonal heat-kernel expansion and the pseudodifferential parametrix underlying (HK1)–(HK5).
   - I. Chavel, *Eigenvalues in Riemannian Geometry*, Academic Press, 1984. Used for the standard spectral theory of the Laplace–Beltrami operator and heat-kernel bounds on closed manifolds.
   - S. Rosenberg, *The Laplacian on a Riemannian Manifold*, Cambridge University Press, 1997. Standard spectral conventions.

2. **Fractional powers of elliptic operators and fractional Sobolev spaces.**
   - E. Di Nezza, G. Palatucci, E. Valdinoci, “Hitchhiker's guide to the fractional Sobolev spaces,” Bull. Sci. Math. 136 (2012), 521–573. Background on fractional Laplacians and Sobolev spaces.
   - M. E. Taylor, *Pseudodifferential Operators and Nonlinear PDE*, Birkhäuser, 1991. Standard elliptic parametrix and principal-symbol calculus for $L^s$ of order $2s$.

3. **Negative-type metrics and resistance metrics.**
   - I. J. Schoenberg, “Metric spaces and positive definite functions,” Trans. Amer. Math. Soc. 44 (1938), 522–536. Background for Hilbert embeddings, squared Hilbert distances and negative-type metrics.
   - D. Kigami, *Analysis on Fractals*, Cambridge University Press, 2001. Resistance forms and resistance metrics.
   - M. Fukushima, Y. Oshima, M. Takeda, *Dirichlet Forms and Symmetric Markov Processes*, 2nd ed., de Gruyter, 2011. The classical Dirichlet-form/strong-Markov resistance metric framework; used only for the contextual statement in Corollary 1.

4. **Polylogarithms and Fourier series on the circle.**
   - Standard formulas for $\operatorname{Li}_{2s}(e^{i\theta})$ and the Fourier expansions of Bernoulli polynomials used in Theorem 4; e.g. DLMF, *NIST Digital Library of Mathematical Functions*, §25.12 (polylogarithms) and §24.8 (Bernoulli polynomials).

## B. Results derived in this report (not taken from the literature)

The following are proved in `report.md` and are the new content of this member directory:

- **Finiteness threshold $s>n/2$** for the fractional Green-kernel resistance $R_s(x,y)$ on a closed Riemannian $n$-manifold, with collapse to infinite distance between distinct points for $0<s\le n/2$ (Theorem 1).
- **Hilbert metric statement** $\rho_s=R_s^{1/2}$ for all $s>n/2$ and the observation that the square root is essential (Theorem 1 and Remark 1).
- **Complete local asymptotic trichotomy** for $R_s$: snowflake exponent $2s-n$ for $n/2<s<n/2+1$ with explicit constant $\kappa_{n,s}$; critical logarithmic law $C_n d^2\log(1/d)$ at $s=n/2+1$; and positive-definite quadratic tensor $Q_s$ for $s>n/2+1$ (Theorem 2).
- **Sharp thresholds $s=(n+1)/2$ and $s=n/2+1$:** failure of the triangle inequality for $R_s$ for all $s>(n+1)/2$; nonexistence of finite-length smooth curves for $\rho_s$ for $n/2<s\le n/2+1$; and the exact circle metric threshold $1/2<s\le1$ (Theorem 3 and Theorem 4).
- **Exact circle model:** polylogarithm formula, closed forms at $s=1$ and $s=2$, small-$\theta$ asymptotics, and the explicit non-length/non-geodesic statements for $R_1$ and $\rho_2$ (Theorem 4).
- **Exact flat-torus and round-sphere formulas** (6.1)–(6.4), including the exact quadratic coefficient on flat tori (Proposition 5).
- **Variational capacity formula** (1.1) (Proposition 1).
- **All numerical checks and thresholds** in `verification.py` and `verification_output.txt`.

No priority claim is made for the general notions of fractional Green kernel, resistance metric, or spectral functional calculus; the contribution here is the exact manifold-level threshold analysis, the critical logarithm, and the explicit counterexamples/solvable geometries listed above.
