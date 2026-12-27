# References and provenance

No literature-priority claim is made. During this run the web search providers returned payment-required errors, so the classical citations below are standard references used from established mathematical background rather than checked against live databases. Every theorem labelled "derived here" was proved in `report.md` and checked in the places indicated by `verify_fractional_sphere.py`.

## 1. Classical and prior results used

### Spectral geometry of spheres and spherical harmonics

- M. Berger, P. Gauduchon, E. Mazet, *Le spectre d'une variété riemannienne*, Lecture Notes in Mathematics 194, Springer, 1971. Used for the spectrum and multiplicities of the round sphere and the standard theta-function heat trace.
- A. Grigor'yan, *Heat Kernel and Analysis on Manifolds*, AMS/IP Studies in Advanced Mathematics 47, 2009. Used for positivity of the heat kernel on connected compact Riemannian manifolds and for heat-kernel functional calculus.
- M. Taylor, *Partial Differential Equations I–III*, Springer. Used for functional calculus of elliptic self-adjoint operators and Schwartz–Peetre locality of differential operators.
- L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, Springer. Used for the Schwartz kernel theorem and the fact that a distribution kernel supported on the diagonal defines a differential operator.

### Conformal fractional Laplacians and conformal geometry

- S. Paneitz, *A quartic conformally covariant differential operator for arbitrary pseudo-Riemannian manifolds*, SIGMA 4 (2008), 036 (original preprint 1983). Classical fourth-order conformal operator.
- C. R. Graham, R. Jenne, L. J. Mason, G. A. J. Sparling, *Conformally invariant powers of the Laplacian I. Existence*, J. London Math. Soc. (2) 46 (1992), 557–565. Existence of conformally covariant powers away from critical orders.
- C. R. Graham, M. Zworski, *Scattering matrix in conformal geometry*, Invent. Math. 152 (2003), 89–118. Fractional conformal Laplacians via scattering.
- T. P. Branson, *Sharp inequalities, the functional determinant, and the complementary series*, Trans. Amer. Math. Soc. 347 (1995), 3671–3742. Fractional conformal operators on spheres and their gamma-ratio eigenvalues.
- T. Branson, *Q-curvature and Poincaré metrics*, Math. Res. Lett. 9 (2002). Critical conformal operators and normalization.
- A. Juhl, *Families of Conformally Covariant Differential Operators, Q-Curvature and Holography*, Progress in Mathematical Physics 69, Birkhäuser, 2013. General conformal operator families.
- C. Fefferman, C. R. Graham, *The Ambient Metric*, Annals of Mathematics Studies 178, Princeton, 2012. Ambient construction and fractional powers.

### Fractional Laplacians on Euclidean space and potential kernels

- N. S. Landkof, *Foundations of Modern Potential Theory*, Springer, 1972. Riesz potentials and the constant of the fractional fundamental solution.
- E. M. Stein, *Singular Integrals and Differentiability Properties of Functions*, Princeton, 1970.
- L. Caffarelli, L. Silvestre, *An extension problem related to the fractional Laplacian*, Comm. Partial Differential Equations 32 (2007), 1245–1260.
- E. Di Nezza, G. Palatucci, E. Valdinoci, *Hitchhiker's guide to the fractional Sobolev spaces*, Bull. Sci. Math. 136 (2012), 521–573. Standard definitions and fundamental solutions.

### Positivity, subordination and maximum principles

- K.-I. Sato, *Lévy Processes and Infinitely Divisible Distributions*, Cambridge, 1999.
- R. L. Schilling, R. Song, Z. Vondraček, *Bernstein Functions: Theory and Applications*, de Gruyter, 2012. Subordination representation of \(e^{-tx^\alpha}\) for \(0<\alpha\le1\).
- Ph. Courrège, *Sur la forme intégro-différentielle des opérateurs de \(C^\infty_K\) dans \(C\) satisfaisant au principe du maximum*, Séminaire Brelot–Choquet–Deny ( Théorie du Potentiel), Exposé 2, 1965–1966. Positive maximum principle and order at most two.
- D. Applebaum, *Lévy Processes and Stochastic Calculus*, 2nd ed., Cambridge, 2009. Generator characterization and symbol order.

### General relativity and conformal initial data

- R. Arnowitt, S. Deser, C. W. Misner, *The dynamics of general relativity*, in Gravitation: An Introduction to Current Research, Wiley, 1962 (arXiv:gr-qc/0405109).
- J. W. York, *Conformally invariant orthogonal decomposition of symmetric tensors on Riemannian manifolds and the initial-value problem of general relativity*, J. Math. Phys. 14 (1973), 456–464; and *Role of conformal three-geometry in the dynamics of gravitation*, Phys. Rev. Lett. 28 (1972), 1082–1085.
- R. M. Wald, *General Relativity*, University of Chicago Press, 1984. Einstein static universe, de Sitter space, initial-value formulation and constraints.
- S. W. Hawking, G. F. R. Ellis, *The Large Scale Structure of Space-Time*, Cambridge, 1973. Static Einstein cylinder, closed FLRW models, hyperbolicity and global structure.
- S. Weinberg, *Gravitation and Cosmology*, Wiley, 1972. Closed FLRW and de Sitter metrics.

### Prior result in this project (contrast only; not duplicated)

- Project volume `results/relativistic_mechanics_findings.tex` (swarm `smy3daw2a`), especially Part I on Lorentz-invariant causal Riesz fractional powers of the flat wave operator. That volume treats flat Minkowski spacetime and a Lorentz-covariant/preferred-frame analysis; the present report treats intrinsic spectral operators on compact constant-curvature spatial slices and conformal fractional Laplacians, which are different objects.

## 2. Results derived in this report

The following are proved in `report.md`; the listed verification section refers to `verify_fractional_sphere.py` and its saved output `verification_output.txt`.

1. **Theorem 2.1:** exact spectrum and multiplicities of \(L_{S^n_R}^\alpha\); heat trace on \(S^3_R\) including the theta identity; local differential iff \(\alpha\in\mathbb N\). Verified in sections 1–2 of the script.
2. **Theorem 3.1 and explicit witness (3.3):** constant-mode obstruction to conformal covariance of spectral fractional Laplacians for \(\alpha\ne n/2\), with explicit \(S^3,\alpha=1/2\) test. Verified in script section 5.
3. **Theorem 3.2:** Stirling-expansion rigidity classifying shifted spectral representations of the conformal operator: only \(\alpha=1/2,1\) with exact shifts \((n-1)^2/4\) and \(n(n-2)/4\). Verified symbolically and numerically in script section 4.
4. **Corollaries 3.3–3.4:** unshifted spherical equality only for \((n,\alpha)=(2,1)\); critical no-go and consequence for spectral fractional constraint operators on \(S^3\). Verified through script sections 3–5.
5. **Theorem 4.1 and Corollary 4.2:** sharp positivity threshold \(\alpha\le n/2\) for \(P_\alpha^{S^n}\), location of negative modes for every admissible \(\alpha>n/2\), and exact exponential instability modes on the static cylinder. Verified in script sections 6 and 9.
6. **Theorem 5.1:** exact conformal Green kernel on \(S^n_R\), positivity, the \(n=3,\alpha=1\) GR-order potential, the point-source potential (5.10), and the beta-integral identity (5.9). Verified in script section 7.
7. **Theorem 6.1 and Corollary 6.2:** immediate second-time-derivative tails for every noninteger \(\alpha>0\), exclusion of finite propagation, and order analysis of integer powers. The nonlocality input is proved in Theorem 2.1; no separate numerical check is needed.
8. **Proposition 7.1:** positivity-preserving threshold \(\alpha\le1\) for the heat semigroup, with exact \(\alpha=2\) counterexample \(f(z)=4+2z-z^2\), \(L^2f(\text{north})=-16\). Verified symbolically in script section 8.
9. **Section 8 / Proposition 8.1:** exact Einstein-static-cylinder dispersion, comparison with the four-dimensional conformal wave shift, negative-mode rates (e.g. \(\alpha=1.6\), \(2.7\)), and zero-mode/dimensional obstructions on closed FLRW and de Sitter slices. Mode rates verified in script section 9.
10. **Appendix A:** summary table of sharp thresholds, all proved or cited in the indicated sections.

No result of this report relies on the numerical checks as a proof; numerical computation is used only for independent verification of exact identities and for displaying signs/rates.
