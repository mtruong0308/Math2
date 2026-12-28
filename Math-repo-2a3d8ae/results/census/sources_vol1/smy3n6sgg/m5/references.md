# References and separation of prior results from results derived here

## 1. Classical and external background

The following sources supply standard definitions, motivation, and analytic facts. The fractional mean curvature sign and ball/cylinder formulas below were re-derived directly from the integral definitions in this report; no claim of literature priority is made.

- **L. Caffarelli, J.-M. Roquejoffre, and O. Savin**, “Nonlocal minimal surfaces,” *Communications on Pure and Applied Mathematics* **63** (2010), 1111–1144, DOI 10.1002/cpa.20331. Standard introduction of the fractional perimeter with kernel $|x-y|^{-n-s}$ and the associated nonlocal mean curvature/first variation.
- **L. A. Caffarelli and Y. Sire**, “Minimal surfaces and free boundaries: recent developments,” *Bulletin of the American Mathematical Society* **57** (2020), 91–106, DOI 10.1090/bull/1673. Survey of regularity and open problems for nonlocal minimal surfaces.
- **N. Abatangelo and E. Valdinoci**, “A notion of nonlocal curvature,” *Numerical Functional Analysis and Optimization* **35** (2014), no. 7–9, 793–815, DOI 10.1080/01630563.2014.901837. Nonlocal directional curvature and classical limits in Euclidean space.
- **E. Di Nezza, G. Palatucci, and E. Valdinoci**, “Hitchhiker's guide to the fractional Sobolev spaces,” *Bulletin des Sciences Mathématiques* **136** (2012), 521–573, DOI 10.1016/j.bulsci.2011.12.004. Fractional Sobolev spaces and elementary fractional-Laplacian normalizations.
- **C. Bucur and E. Valdinoci**, *Nonlocal Diffusion and Applications*, Lecture Notes of the Unione Matematica Italiana 20, Springer, 2016, DOI 10.1007/978-3-319-28739-3. Background on nonlocal operators and integral identities.

Elementary ingredients used in the proofs are standard and are proved inline to keep the report self-contained:
- the Gaussian-gamma/polar-coordinate integral (Lemma 6);
- the beta/gamma evaluation of spherical cap integrals;
- the spherical and hyperbolic laws of cosines;
- the distributional first variation of a domain indicator;
- polar and Fermi normal coordinates on Riemannian manifolds.

## 2. Project material used only as background

The following existing project files were consulted only to avoid duplication and to align conventions; none of the numbered theorems in `report.md` is copied from them.

- `results/fractional_calculus_survey.tex`: general fractional Laplacian and fractional Sobolev background, Caffarelli–Silvestre extension, and open problems. It mentions fractional perimeter/nonlocal minimal surfaces only as background/open problems, without the curved-space finiteness threshold, exact cylinder/slab formulas, periodic sign reversal, or sphere sign theorem proved here.
- `results/fractional_general_relativity_findings.tex`: spectral and conformal fractional operators on round spheres, fractional geodesic/Jacobi flow, fractional conformal curvature, and related relativistic topics. The present report uses none of those operators; it studies the geodesic-distance fractional perimeter and its first variation.
- `results/fractional_pde_findings.tex`: bounded-domain fractional Dirichlet/Neumann PDE problems. Not used in the proofs here.
- `results/relativistic_mechanics_findings.tex`: flat-spacetime fractional wave/Klein–Gordon and proper-time topics. Not used here.

## 3. Results derived in this member report

The following results are proved in `report.md` and are separate from classical background:

- **Theorem 1:** sharp local threshold $\alpha<1$ and sharp far-field criterion $\int^\infty\psi^{n-1}r^{-n-\alpha}<\infty$; for power growth $\psi\sim r^\gamma$ this is $1+(n-1)\gamma<n+\alpha$.
- **Corollary 2:** full obstruction on $\mathbb H^n$ for every $\alpha\in(0,1)$, Euclidean and compact admissibility, and power-law warped examples.
- **Theorem 3:** first variation on a Riemannian manifold in the unnormalized geodesic kernel convention.
- **Proposition 4 and Corollary 5:** complement antisymmetry, isometry covariance, and exact reflection-minimal examples: equators on $\mathbb S^n$, half-slabs on flat tori and flat cylinders, and regional hyperplanes in $\mathbb H^n$.
- **Lemma 6 and Theorem 7:** exact fractional mean curvatures and perimeters of Euclidean slabs, balls, and cylinders, including $C_{n,m,\alpha}$ transverse reduction.
- **Theorem 8:** sharp transverse-dimension threshold as $\alpha\uparrow1$: finite limit for $m=1$, $(1-\alpha)^{-1}$ divergence proportional to $(m-1)$ for $m\ge2$.
- **Corollary 9:** topological sign reversal between Euclidean slabs (positive curvature) and periodic half-slabs (zero curvature).
- **Theorem 10:** exact sign threshold for geodesic balls on $\mathbb S^n$ at radius $\pi/2$, via the one-dimensional polar integral (5.1).
- **Computational checks:** `verify_fractional_perimeter.py` and `verification_output.txt`.

No statement about priority in the literature, physical validity, or replacement of general relativity is made.
