# References and Attribution

This file separates classical/prior literature from results derived in this report. No claim of priority is made for the derived items.

## Classical and standard background

1. **De Rham-Hodge theory, spectral geometry, heat kernels.**
   - F. W. Warner, *Foundations of Differentiable Manifolds and Lie Groups*, Springer, 1983 (Hodge decomposition, de Rham cohomology).
   - P. B. Gilkey, *Invariance Theory, the Heat Equation, and the Atiyah-Singer Index Theorem*, 2nd ed., CRC Press, 1995 (Hodge Laplacians on forms, heat asymptotics, McKean-Singer supertrace).
   - N. Berline, E. Getzler, M. Vergne, *Heat Kernels and Dirac Operators*, Springer, 1992 (Dirac/Hodge-de Rham operator, supertrace and index).
   - M. F. Atiyah, R. Bott, V. K. Patodi, "On the heat equation and the index theorem", *Invent. Math.* 19 (1973), 279-330.
   - H. M. Farkas, I. Kra, *Riemann Surfaces*, Springer (for standard torus Fourier decompositions; the explicit form calculations here are self-contained).

2. **Pseudodifferential functional calculus.**
   - R. T. Seeley, "Complex powers of an elliptic operator", *Proc. Sympos. Pure Math.* 10 (1967), 288-307.
   - M. A. Shubin, *Pseudodifferential Operators and Spectral Theory*, Springer, 2001.
   These justify treating \(A_{s,k}=\Delta_k^{(s-1)/2}\) as a classical pseudodifferential spectral multiplier of order \(s-1\) (modulo smoothing), and \(\Delta_k^s\) of order \(2s\).

3. **Spherical harmonics and Laplacians on spheres.**
   - S. Helgason, *Groups and Geometric Analysis*, AMS (spherical functions and invariant differential operators).
   - G. B. Folland, *Spherical Harmonics and 3D Geometric Analysis*, or standard treatment of scalar spherical harmonics on \(S^2\): eigenvalues \(\ell(\ell+1)\) and multiplicities \(2\ell+1\).
   The extension to 1-forms on \(S^2\) and to scalar/top forms on \(S^n\) in Theorems 3.2-3.3 is proved directly in the report from Hodge decomposition and the scalar spectrum.

4. **Bernstein functions and subordination.**
   - R. L. Schilling, R. Song, Z. Vondraček, *Bernstein Functions: Theory and Applications*, 2nd ed., de Gruyter, 2012.
   Used in Proposition 3.5(1): \((-Δ)^s\) heat semigroup is subordinate to the classical positive heat semigroup for \(0<s\le1\). The circle alternating-series counterexample for \(s=2\) and \(s\ge2\) is elementary and proved here.

## Related fractional-form literature (prior/adjacent)

5. **Fractional Gaussian forms on manifolds.**
   - S. Cao and S. Sheffield, "Fractional Gaussian forms and gauge theory: an overview", arXiv:2406.19321 (2024), 84 pp.
   They define fractional Gaussian \(k\)-forms via spectral powers \((-\Delta)^{-s/2}\) of the Hodge Laplacian and discuss exact/coexact projections. That line concerns random fields and negative spectral powers; the present report instead treats positive powers \(\Delta_k^s\), a nilpotent fractional complex, no-go rigidity, exact spectra, and circle counterexamples. The fiber-level exact/coexact decomposition on tori is checked independently here.

6. **Anchored Riemann-Liouville fractional de Rham complex.**
   - M. Fritz, "A fractional de Rham complex for coframe-attached Maxwell equations", arXiv:2607.09300 (2026), math.DG.
   This constructs a coordinate-anchored algebraic complex from Riemann-Liouville primitives, explicitly notes failure of graded derivation for the ordinary wedge product, and studies Maxwell-type systems on bounded rectangles. It is distinct from the intrinsic closed-manifold spectral construction (1.2) and from the global locality/no-go theorem proved in Section 2 here.

## Project background volumes (not duplicated)

7. `results/fractional_calculus_survey.tex` in the parent project: general fractional Laplacian definitions, integral versus spectral on domains, boundary behavior, Sobolev spaces.
8. `results/fractional_general_relativity_findings.tex`: spectral fractional operators on round spheres for scalar functions, conformal covariance tests, fractional geodesic/congruence flow, lensing, horizon thermodynamics, etc.
9. `results/fractional_pde_findings.tex`: bounded-domain and interval fractional PDE boundary-layer results.
10. `results/relativistic_mechanics_findings.tex`: flat-spacetime fractional wave/Klein-Gordon and proper-time dynamics.

This report does not redo those scalar/sphere conformal or bounded-domain results; its objects are differential forms, exterior complexes, Hodge Laplacians on all form degrees, de Rham cohomology, graded derivations, and local differential-geometric obstructions.

## Results derived in this report

The following are proved here and are not taken from the literature cited above:

- Fractional exterior derivative and codifferential \(d^{(s)}=dA_s\), \(\delta^{(s)}=A_s\delta\), their nilpotence, adjunction, identical kernels/images, and exact identity \(d^{(s)}\delta^{(s)}+\delta^{(s)}d^{(s)}=\Delta^s\) (Theorem 1.3).
- Fractional Hodge-de Rham operator \(D_s\), symmetric pairing of spectra, and index \(\chi(M)\) (Corollary 1.4).
- Locality/rigidity no-go theorem for graded derivations and its corollary for fractional exterior differentiation (Theorem 2.1, Corollary 2.2).
- Exact torus spectrum, fiber projections, and heat asymptotic formula (Theorem 3.1).
- Exact fractional spectra on round \(S^2\) in degrees 0,1,2 and scalar/top \(S^n\) extension (Theorems 3.2, 3.3).
- Fractional McKean-Singer supertrace and trace-class boundary at \(s=0\) (Theorem 3.4).
- Positivity for \(0<s\le1\) and explicit failure for \(s=2\) and all \(s\ge2\) on \(S^1\) (Proposition 3.5).
- Exact circle product-rule and pathwise Stokes defects (Propositions 4.1, 4.2).
- All numerical/symbolic checks in `verify_fractional_hodge.py` and saved output `verification_output.txt`.
