# References and separation of prior and derived results

## 1. Classical differential geometry used as background

The following standard facts are used without reproof: local triviality along a path, the gauge transformation law (1.1), the ordinary ODE for parallel transport, curvature as \(F=dA+A\wedge A\), holonomy and the Ambrose–Singer infinitesimal-holonomy interpretation, and Bianchi's identity.

1. S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience/Wiley, 1963. (Connections on principal bundles, parallel transport, curvature, holonomy, Bianchi identity.)
2. S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. II, Interscience/Wiley, 1969. (Holonomy and related global topics.)
3. J. W. Milnor and J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76, Princeton University Press, 1974. (Principal bundles, structure groups, characteristic classes.)
4. M. Nakahara, *Geometry, Topology and Physics*, 2nd ed., Institute of Physics Publishing, 2003. (A standard reference for the convention \(\nabla_{\dot\gamma}v=e(\dot v+Av)\) and gauge transformations.)

## 2. Fractional calculus and special functions used as background

The Caputo derivative, its relation to the Riemann–Liouville derivative, the Volterra integral formulation and the Mittag–Leffler function are classical.

5. M. Caputo, "Linear models of dissipation whose \(Q\) is almost frequency independent—II", *Geophysical Journal of the Royal Astronomical Society* **13** (1967), 529–539.
6. I. Podlubny, *Fractional Differential Equations*, Academic Press, 1999. (Caputo derivative, Laplace transforms, Mittag–Leffler functions.)
7. A. A. Kilbas, H. M. Srivastava and J. J. Trujillo, *Theory and Applications of Fractional Differential Operators*, Elsevier, 2006.
8. K. Diethelm, *The Analysis of Fractional Differential Equations: An Application-Oriented Exposition Using Differential Operators of Caputo Type*, Lecture Notes in Mathematics 2004, Springer, 2010. DOI:10.1007/978-3-642-14574-2. (Well-posedness of Caputo initial-value problems and Volterra equations.)
9. R. Gorenflo, A. A. Kilbas, F. Mainardi and S. V. Rogosin, *Mittag-Leffler Functions, Related Topics and Applications*, 2nd ed., Springer Monographs in Mathematics, 2020. DOI:10.1007/978-3-662-61550-8. (Entire Mittag–Leffler series and asymptotics.)
10. K. Diethelm, V. Kiryakova, Y. Luchko, J. A. T. Machado and V. E. Tarasov, "Trends, directions for further research, and some open problems of fractional calculus", *Nonlinear Dynamics* **107** (2022), 3245–3270. DOI:10.1007/s11071-021-07158-9.
11. NIST Digital Library of Mathematical Functions, §5 (Gamma function), https://dlmf.nist.gov/5. (Digamma monotonicity and Euler gamma identities; elementary proof of the needed gamma-ratio bound is also included in Lemma 2.2 of `report.md`.)

## 3. Project background consulted (not duplicated)

The project files below were read only as background, to avoid repeating their results. In particular, the present report does not study fractional Laplacians on constant-curvature spheres, fractional conformal scalar curvature data, fractional geodesic/Jacobi congruence flow, or fractional Dirichlet/Neumann boundary-value problems.

12. `results/fractional_calculus_survey.tex` — background on Caputo and Riemann–Liouville operators, Volterra equations, Mittag–Leffler functions and open problems in general fractional calculus.
13. `results/fractional_general_relativity_findings.tex` — background on the project's covariant Caputo derivative along a curve, fractional geodesic/Jacobi equations, and fractional variational gravity. Those constructions start from an ordinary connection or parallel frame and differentiate covariant components; the present report instead replaces the parallel-transport ODE itself by a Caputo equation and tests holonomy/gauge/curvature properties. The two notions should not be identified.

## 4. Results derived in this report

The following are proved in `report.md` and are not attributed to the literature:

- **Lemma 2.1:** non-semigroup property of \(t\mapsto E_\alpha(z_0t^\alpha)\) for \(0<\alpha<1\), \(z_0\ne0\).
- **Lemma 2.2:** \(1<\Gamma(2\alpha+1)/\Gamma(\alpha+1)^2<2\) for \(0<\alpha<1\), and the unitarity coefficient \(c_\alpha=2/\Gamma(2\alpha+1)-1/\Gamma(\alpha+1)^2>0\).
- **Proposition 1.2:** Volterra well-posedness and Picard series for the Caputo transport problem.
- **Theorem 3.1:** failure of the path-groupoid cocycle law for Caputo parallel transport.
- **Theorem 3.2:** characterization of convolution kernels admitting a semigroup for a constant connection coefficient: only constant kernels do.
- **Theorem 3.3:** failure of covariance under time-dependent gauge transformations.
- **Theorem 3.4:** failure of reparametrization invariance for regular monotone parametrizations, with the exact first-variation formula (3.9).
- **Theorem 3.5:** failure of Hermitian/metric compatibility, path reversal, and membership in the structure group; exact coefficient formula (3.11)–(3.13).
- **Proposition 3.6:** first-order nonabelian SU(2) concatenation defect (3.14).
- **Proposition 4.1:** exact flat \(S^1\) and flat-torus fractional holonomy formulas and nonmultiplicativity.
- **Proposition 4.2:** smooth contractible circle in a flat connection with nonidentity fractional holonomy, exact integral \(J_\alpha<0\) and \(r^\alpha\) scaling.
- **Proposition 4.3:** exact magnetic-circle holonomy \(E_\alpha(-\kappa B2^{\alpha-1}\pi^\alpha r^{\alpha+1})\) and \(r^{\alpha+1}\) scaling.
- **Proposition 4.4:** exact parametrization-dependence coefficient on a fixed circle, formula (4.13).
- **Theorem 5.1 and Corollary 5.2:** nonexistence of a single loop-scaling exponent defining a curvature tensor from fractional holonomy, and the resulting Bianchi obstruction.
- **Theorem 6.1 and Proposition 6.2:** sharpness of \(\alpha=1\), convergence as \(\alpha\uparrow1\), and the obstruction for \(\alpha>1\) with zero initial derivative.

## 5. Status regarding novelty

No claim of priority is made. We did not locate a standard treatment that isolates the exact Caputo-parallel-transport obstruction package proved here, but literature search is not exhaustive; the value of this note lies in the self-contained proofs and the explicit exact examples, not in a priority assertion.
