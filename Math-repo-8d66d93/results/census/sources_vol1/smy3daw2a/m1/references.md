# References and provenance

No literature-priority claim is made.  Web search was unavailable during this run (the configured search providers returned payment-required errors), so classical attributions below are standard textbook/well-known results as used in the local survey; exact bibliographic details should be checked against a library copy before external publication.

## A. Classical relativity and continuum/fractional tools

1. L. D. Landau and E. M. Lifshitz, *Fluid Mechanics*, 2nd English ed., Pergamon Press, 1987.  Relativistic perfect-fluid stress-energy tensor, linearised hydrodynamics and viscous stress.
2. C. Cattaneo, “Sulla conduzione del calore,” *Atti Sem. Mat. Fis. Univ. Modena* **3** (1948), 83–101.  Relaxation (telegraph) modification of Fourier's law.
3. W. Israel, “Nonstationary irreversible thermodynamics: a causal relativistic theory,” *Ann. Phys.* **100** (1976), 310–331.
4. W. Israel and J. M. Stewart, “Transient relativistic thermodynamics and kinetic theory,” *Ann. Phys.* **118** (1979), 341–372; J. M. Stewart, “On transient relativistic thermodynamics and kinetic theory,” *Proc. R. Soc. A* **357** (1977), 59–75.  Causal Israel--Stewart relaxation hydrodynamics and characteristic-speed discussion.
5. F. Mainardi, *Fractional Calculus and Waves in Linear Viscoelasticity: An Introduction to Mathematical Models*, Imperial College Press, 2010.  Fractional Maxwell/Scott--Blair models, Mittag--Leffler relaxation kernels, branch-cut representations.
6. R. L. Bagley and J. Torvik, “A theoretical basis for the application of fractional calculus to viscoelasticity,” *J. Rheol.* **27** (1983), 201–210, and “On fractional calculus models of viscoelasticity,” *J. Rheol.* **30** (1986).  Thermodynamic/passivity constraints for fractional viscoelastic models.
7. I. Podlubny, *Fractional Differential Equations*, Academic Press, 1999.  Caputo/Riemann--Liouville definitions and Laplace-transform identities.
8. K. Diethelm, V. Kiryakova, Y. Luchko, J. A. T. Machado and V. E. Tarasov, “Trends, directions for further research, and some open problems of fractional calculus,” *Nonlinear Dynamics* **107** (2022), 3245–3270 (arXiv:2108.04241).  General Sonine-kernel calculus and open-problem context.

## B. Prior accepted project inputs consulted

1. `results/fractional_calculus_survey.tex` — warnings on coordinate-directed Riemann--Liouville/Caputo vector calculus and formal fractional Maxwell systems not being a unique Lorentz-invariant replacement; dimensional bookkeeping; springpot/Scott--Blair viscoelasticity; passivity and complete-monotonicity discussion (especially §5 and the viscoelasticity subsection).
2. `results/open_problem_7_2_findings.md` (swarm `smy2y9i43`) — Sonine kernel pairs, Laplace uniqueness, complete-monotonicity and positivity criteria, and the distinction between Caputo and Riemann--Liouville initial-data defects.  Used here as background for the causal memory formulation and for the statement that Caputo/Riemann--Liouville choices affect initial data.
3. `results/open_problem_7_3_findings.md` (swarm `smy38lic5`) — work-passivity criterion for relaxation kernels, active versus passive kernels, complete monotonicity, and non-CM passive examples.  Used for the general passivity interpretation of $\operatorname{Re}\widehat G(i\omega)$ and for the contrast between passivity, stability and physical admissibility.
4. `results/friction_findings.pdf` (swarm `smy3a7b4s`) — positive-real/cycle-work formulas and the statement that passivity of a hereditary kernel is distinct from other physical constraints; the present report treats the hydrodynamic continuum rather than point friction.
5. Prior archives `.ultramath/smy2y9i43/`, `.ultramath/smy38lic5/`, `.ultramath/smy3a7b4s/` — consulted only through the synthesis files above for general background; no theorem is quoted from them without the synthesis statement.

## C. Results proved in this report

The following results are established here with proofs in `report.md`:

- **Proposition 2.1**: exact cut-plane integral representation of the fractional Maxwell relaxation modulus $G_\alpha$ for $0<\alpha<1$; positivity, complete monotonicity, total integral $\eta$.
- **Proposition 2.2 and Corollary 2.3**: exact high-frequency real part $\operatorname{Re}\widehat G_\alpha(i\omega)$; passivity for $0<\alpha\le1$; active frequencies for $1<\alpha<2$; sinusoidal work formula.  (The general passivity/storage interpretation is classical/prior, but the explicit fractional-Maxwell calculation is done here.)
- **Theorems 3.1 and 3.2**: shear dispersion $\tau^\alpha s^{\alpha+1}+s+(\eta/w)k^2=0$; no roots in $\operatorname{Re}s\ge0$ for $0<\alpha\le1$; exact high-$k$ asymptotics $s_\pm\sim(Ck^2/\tau^\alpha)^{1/(1+\alpha)}e^{\pm i\pi/(1+\alpha)}$; unbounded phase speed for $0<\alpha<1$; high-$k$ instability for $1<\alpha<2$; exact Cattaneo quadratic at $\alpha=1$.
- **Theorems 4.1--4.3 and Corollary 4.4**: longitudinal sound dispersion; stability for $0<\alpha\le1$; high-$k$ asymptotics and instability for $1<\alpha<2$; Cattaneo characteristic matrix, exact characteristic speeds $v_L=\sqrt{c_s^2+\eta_L/(w\tau)}$ (units $c=1$), stability, finite propagation speed and explicit subluminality condition plus superluminal parameter example.
- **Theorem 5.1 and Remark 5.2**: exact shear Green function Laplace--Fourier formula and a proof that for $0<\alpha<1$ its support is not contained in any finite light cone; contrast with the sharp $\alpha=1$ front.
- **Lemma 6.1, Proposition 6.2 and Counterexample 6.3**: boost transformation of the fractional derivative symbol; preferred-frame anomaly of coordinate-time fractional constitutive laws; explicit scalar shear model with a spurious rest-frame root at $k'=0$ (exact root $s'=2$ for $\gamma=2,\alpha=1/2$).
- **Numerical verification**: `verify.py` and its saved output `verification_output.txt` check the symbolic characteristic polynomials, Routh determinant, kernel integral representation, signs of $\operatorname{Re}\widehat G(i\omega)$, root asymptotics/log-slopes, Cattaneo roots and speeds, Laplace Green exponent and the naive-boost root.

## D. Not established / open

See Section 8 of `report.md`: nonlinear well-posedness and covariant proper-time fractional constitutive laws; general characterization of passive causal kernels (outside the one-parameter fractional Maxwell family); full 3+1D anisotropic/rotating backgrounds; thermodynamic interpretation of the active regime; proper-time Caputo initial data under boosts; connections to kinetic theory and subordination.
