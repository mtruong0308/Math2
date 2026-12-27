# References and separation of prior versus derived results

## A. Classical and prior background used

1. **Euclidean curve shortening.** M. Gage and R. S. Hamilton, *The heat equation shrinking convex plane curves*, J. Differential Geom. **23** (1986), 69--96; M. A. Grayson, *The heat equation shrinks embedded plane curves to round points*, J. Differential Geom. **26** (1987), 285--314. These establish the classical \(\alpha=1\) flow, circle extinction, and the \(1-m^2\) linearized eigenvalues used as a consistency check in (5.12).

2. **Fractional powers of Laplacians.** The spectral definition \(A^\alpha\) via the spectral theorem, its domain description, and its elliptic mapping properties on closed one-dimensional manifolds are standard. For equivalent definitions of the fractional Laplacian in \(\mathbb R^n\), see M. Kwaśnicki, *Ten equivalent definitions of the fractional Laplace operator*, Fractional Calculus and Applied Analysis **20** (2017), 7--51. The definition used here is the spectral one intrinsic to the Laplace--Beltrami operator of the curve, not the restricted or conformal fractional Laplacian.

3. **Fractional perimeter and fractional mean curvature.** L. Caffarelli, J.-M. Roquejoffre, and O. Savin, *Nonlocal minimal surfaces*, Comm. Pure Appl. Math. **63** (2010), 1111--1144, and subsequent fractional-perimeter literature. Those flows are driven by first variations of fractional perimeter and differ from the spectral-order geometric flow (1.3) studied here.

4. **Spectral perturbation theory.** The divided-difference formula for the Fréchet derivative of a spectral function is the finite-dimensional/compact-resolvent Daleckii--Krein formula; the version used in Lemma 2.2 is standard. The unitary conjugation in Lemma 2.1 is elementary Hilbert-space theory.

5. **Project background volumes (background only, not duplicated here).** The following project files were consulted for overlap avoidance but are not used as premises for any theorem below:
   - `results/fractional_calculus_survey.tex` (fractional Laplacians, Sobolev spaces, bounded-domain variants);
   - `results/fractional_general_relativity_findings.tex` (fractional geodesic/congruence flow and other spacetime constructions);
   - `results/relativistic_mechanics_findings.tex` if present under its project filename, and `results/fractional_pde_findings.tex`.
   None of them treats the intrinsic spectral fractional curve-shortening equation (1.3), its circle linearization (5.3), or the tangential obstruction (6.3).

## B. Results derived in this report

The following are proved in `report.md` and are not quoted from the literature:

- **Definition 1.1:** the intrinsic spectral fractional curve-shortening flow \(\partial_tX=-(-\Delta_{g_X})^\alpha X\).
- **Lemma 2.1--2.2:** the measure-corrected variation of the Laplace--Beltrami operator and the divided-difference spectral derivative used in linearization.
- **Proposition 3.1:** reparametrization, Euclidean-isometry and scaling covariance; scaling exponent \(2\alpha\); recovery of classical curve shortening at \(\alpha=1\).
- **Theorem 4.1:** exact circle solution \(R(t)^{2\alpha}=R_0^{2\alpha}-2\alpha t\), extinction time \(T_\alpha(R_0)=R_0^{2\alpha}/(2\alpha)\), and self-similar profile.
- **Corollary 4.2:** exact extinction-time sensitivity (4.5) and the \(\alpha=\tfrac12\) transition.
- **Theorem 5.1:** the complete linearized normal spectrum
  \[
  \mu_0=2\alpha-1,\quad \mu_1=0,\quad
  \mu_m=-\frac{(m-1)(m+1)^{2\alpha}+(m+1)(m-1)^{2\alpha}}{2m}\quad(m\ge2).
  \]
- **Corollary 5.2:** sign classification, the sharp threshold at \(\alpha=\tfrac12\), the classical identity \(\mu_m(1)=1-m^2\), and the half-Laplacian identity.
- **Proposition 6.1:** the non-normality coefficient
  \[
  \langle(-\Delta_{g_{X_\varepsilon}})^\alpha X_\varepsilon,T_\varepsilon\rangle
  =\varepsilon\frac{3^{2\alpha}-9}{4}\sin(2\theta)+O(\varepsilon^2),
  \]
  which vanishes solely at \(\alpha=1\).
- **Section 7 and `verify.py`:** independent symbolic/numerical checks, direct Fourier-spectral discretization, and centered finite-difference checks.

## C. Items not claimed

No priority claim is made for the flow or any formula. No physical theory or replacement for classical curve shortening is proposed. Global existence, embeddedness and convexity preservation, nonlinear convergence, and a gradient-flow interpretation are left open.
