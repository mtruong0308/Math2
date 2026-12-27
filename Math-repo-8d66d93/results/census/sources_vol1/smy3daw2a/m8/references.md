# References and provenance for m8 report

This file separates (A) standard relativistic and fractional-calculus background, (B) accepted project inputs used here, and (C) results proved in this member report. No literature-priority claim is made for any result in `report.md`. Bibliographic details for the fractional-analysis items below were taken from the companion survey's bibliography (`results/fractional_calculus_survey.tex`); external web search was unavailable for this run (`ceramic` returned a payment/availability error), so no additional priority or novelty assertion rests on web sources.

## A. Classical relativity and fractional-calculus tools

### Relativistic kinematics and four-force geometry

- C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation*, W. H. Freeman, 1973. Standard reference for Minkowski geometry, proper time, four-velocity and four-force normalization.
- S. Weinberg, *Gravitation and Cosmology: Principles and Applications of the General Theory of Relativity*, Wiley, 1972. Standard special-relativistic kinematics and energy-momentum conventions.
- W. Rindler, *Relativity: Special, General, and Cosmological*, 2nd ed., Oxford University Press, 2006. Proper-time and rapidity kinematics.

These are used only for standard identities such as \(u^2=1\), \(u\cdot \dot u=0\), \(p^2=m^2\), and \(dE/d\tau=f\cdot U\). The four-force decomposition and the passivity distinctions in Section 1 are proved directly in the report.

### Fractional integrals, Caputo/Riemann--Liouville initial data, and Mittag--Leffler functions

- A. A. Kilbas, H. M. Srivastava, and J. J. Trujillo, *Theory and Applications of Fractional Differential Equations*, Elsevier, 2006. Definitions of RL/Caputo operators, Laplace transforms, Sonine kernels.
- I. Podlubny, *Fractional Differential Equations*, Mathematics in Science and Engineering 198, Academic Press, 1999. Caputo initial-value problems and Mittag--Leffler solutions.
- R. Gorenflo, A. A. Kilbas, F. Mainardi, and S. V. Rogosin, *Mittag-Leffler Functions, Related Topics and Applications*, 2nd ed., Springer Monographs in Mathematics, 2020 (1st ed. 2014). Entire series, asymptotics, Laplace-Stieltjes representations.
- H. Pollard, "The completely monotonic character of the Mittag--Leffler function \(E_\alpha(-x)\)," *Bulletin of the American Mathematical Society* **54** (1948), 1115--1116, DOI:10.1090/S0002-9904-1948-09132-7. Complete monotonicity for \(0<\alpha\le1\).
- K. Diethelm, *The Analysis of Fractional Differential Equations*, Lecture Notes in Mathematics 2004, Springer, 2010. Caputo equations and function spaces.
- F. Mainardi, *Fractional Calculus and Waves in Linear Viscoelasticity*, Imperial College Press, 2010. Relaxation/hereditary kernels and fractional models.
- R. L. Bagley and P. J. Torvik, "On the fractional calculus model of viscoelastic behavior," *Journal of Rheology* **30** (1986), 133--155, DOI:10.1122/1.549887. Thermodynamic/passivity constraints in fractional viscoelasticity (background only; not used as a theorem about point particles).

### Companion survey and warnings used as modeling constraints

- Project file `results/fractional_calculus_survey.tex` (and its compiled PDF). Used for the warnings that coordinate-directed fractional vector calculus and formal fractional Maxwell systems are not a canonical Lorentz-invariant replacement, for the distinction between Caputo and RL initial data, for dimensional bookkeeping, and for the summary of Mittag--Leffler relaxation.
- The survey's bibliography supplied the exact entries for Pollard (1948), Gorenflo et al., Kilbas et al., Podlubny, Mainardi, and Bagley--Torvik.

## B. Prior accepted project inputs

These are used only where explicitly cited; no result of this report is copied from them.

- `results/open_problem_7_2_findings.md` (swarm `smy2y9i43` synthesis):
  - Caputo/RL initial-data defects and the boundary-jet structure of fractional operators (m1, m7).
  - General Sonine-kernel framework, kernel pairs \((\kappa,k)\), and the relaxation solution/complete-monotonicity criterion cited in Section 6 (m1 Theorem 4.3; m5/m8 for Sonine pairs).
  - The prior synthesis's statement that for exponential-order \(L^1\) pairs all relaxation solutions are completely monotone iff \(\kappa\) (equivalently \(k\)) is completely monotone. This is cited in Section 6 and is not reproved here.
- `results/open_problem_7_3_findings.md` (swarm `smy38lic5` synthesis):
  - Typed kernel background and the distinction between additive memory, distributed lag, and dilation kernels. Consulted for context; no theorem is imported.
- `results/friction_findings.pdf` / `results/friction_findings_humanized.tex`:
  - Prior verified friction/Sonine/fractional-oscillator material. Consulted as background for passivity and non-identifiability; this report does not duplicate its oscillator or Sonine classification.
- Archives `.ultramath/smy2y9i43/`, `.ultramath/smy38lic5/`, `.ultramath/smy3a7b4s/` were not modified. Their syntheses were used as background; all new definitions, proofs, counterexamples, and scripts are in `.ultramath/smy3daw2a/m8/`.

## C. Results proved in this report (no priority claim)

All of the following are established by self-contained proofs in `report.md`; the numerical and symbolic scripts are independent consistency checks, not substitutes for proof.

1. **Four-force mass-shell geometry** (Section 1):
   - \(f=\dot m\,u+m\dot u\), \(u\cdot f=\dot m\), and \(u\cdot\dot u=0\) for \(u^2=1\) (Proposition 1.1).
   - Fixed rest mass implies \(u\cdot f=0\); strict \(u\cdot f<0\) is rest-mass loss; medium-relative passivity is \(f\cdot U\le0\) (Corollary 1.2).
   - Explicit failures of three naive relativistic friction laws (Counterexample 1.3).

2. **Mittag--Leffler kernel lemma** (Section 2):
   - Positive Stieltjes density \(p_{\alpha,\lambda}(r)>0\) and representation \(E_\alpha(-\lambda t^\alpha)=\int e^{-rt}p_{\alpha,\lambda}(r)\,dr\) (Lemma 2.1).
   - Strict positivity, decrease, small-time derivative singularity \(E' \sim -\lambda t^{\alpha-1}/\Gamma(\alpha)\), and large-time tail \(t^{-\alpha}/(\lambda\Gamma(1-\alpha))\).
   - Unique Caputo relaxation solution, RL initial-data obstruction, and non-existence of nonzero finite-derivative solutions (Lemma 2.2).

3. **Covariant proper-time fractional friction model** (Section 3):
   - Scalar Caputo law \({}^{C}D_{0+}^\alpha\rho=-\lambda\rho\) on relative rapidity, reconstructed to a unit timelike four-velocity \(u=\cosh\rho\,U+\sinh\rho\,N\) on the mass hyperboloid (Theorem 3.1).
   - Exact mass shell \(p^2=m^2\), four-force orthogonal to \(u\), strict medium-relative energy passivity \(f\cdot U\le0\), causal speed \(v=\tanh\rho<1\).
   - No finite stopping; exact algebraic tails for momentum, energy and speed; singular initial acceleration with finite impulse; infinite spatial displacement for \(0<\alpha<1\) versus finite displacement for \(\alpha=1\).
   - Poincare covariance under simultaneous transformations of \(U,N,u\) (Proposition 3.3).

4. **Naive covariantization counterexamples** (Section 4):
   - Componentwise Caputo four-velocity drag \(D_C^\alpha u=-\lambda u\) violates \(u^2=1\) (Counterexample 1.3(c) using Lemma 2.2).
   - Parallel \(dp/d\tau=-\kappa u\) gives constant velocity and linearly decreasing rest mass.
   - Coordinate-time Caputo velocity law is not boost invariant; exact rest-worldline boost contradiction (Section 4.2).
   - Proper-time rapidity drag and medium-time velocity drag differ; exact mismatch ratio \(g(v_0)=(1-v_0^2)^{3/2}\operatorname{artanh}v_0/v_0\) (Section 4.3).

5. **Asymptotic and identifiability statements** (Section 5):
   - Leading late-time amplitude \(A=\rho_0/[\lambda\Gamma(1-\alpha)]\) and exact parameter degeneracy \((\rho_0,\lambda)\mapsto(c\rho_0,c\lambda)\) (Proposition 5.1).
   - Short-time exponent/coefficient resolves the degeneracy; integer exponential versus fractional power tail.
   - Apparent laboratory-time damping coefficient \(\lambda g(v_0)\) at \(\alpha=1\) (Proposition 5.2).
   - Reservoir four-momentum transfer and its spacelike invariant square (Proposition 5.3).

6. **Verification artefacts**:
   - `verify_symbolic.py` + `verify_symbolic_output.txt`: SymPy checks of the algebraic identities, signs, boost/naive-force expressions, and mismatch-function limits.
   - `verify.py` + `verify_output.txt`: 50-digit mpmath checks of the Stieltjes representation, monotonicity, asymptotics, mass-shell violation, boost contradiction, mismatch ratio, and rapidity-model signs/tails. All assertions pass.

## D. Items not verified or open

- No claim is made about priority in the literature for relativistic fractional drag or proper-time Caputo rapidity laws. External search was not available; the report is self-contained and avoids priority claims.
- General Sonine-kernel positivity and stopping laws beyond the power kernel are only related to the prior accepted criterion and listed as open.
- Higher fractional orders \(1<\alpha<2\), nonlinear drag laws, variable media, curved spacetime, and finite-data statistical identifiability are explicitly left open in Section 7 of `report.md`.
