# References and provenance separation

No literature-priority claim is made. This file separates (A) classical relativity and kinetic-theory tools, (B) fractional-calculus tools, (C) accepted prior inputs of this project used as background, and (D) results proved in this member report.

## A. Classical relativity and relativistic kinetic theory (standard tools)

- F. Jüttner, *Das Maxwellsche Gesetz der Geschwindigkeitsverteilung in der Relativtheorie*, Annalen der Physik **339** (1911), 856–882. (Jüttner equilibrium $A e^{-\beta U\cdot p}$.)
- S. R. de Groot, W. A. van Leeuwen, and C. G. van Weert, *Relativistic Kinetic Theory: Principles and Applications*, North-Holland, 1980. (Mass-shell phase space, invariant measure, currents and stress-energy tensor.)
- C. Cercignani and G. M. Kremer, *The Relativistic Boltzmann Equation: Theory and Applications*, Birkhäuser, 2002. (Relativistic transport, conservation laws, H-theorem.)
- W. Israel and J. M. Stewart, *Transient relativistic thermodynamics and kinetic theory*, Annals of Physics **118** (1979), 341–372. (Relativistic kinetic/fluid relaxation context.)
- R. M. Wald, *General Relativity*, University of Chicago Press, 1984; or C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation*, Freeman, 1973. (Minkowski causality, Cauchy surfaces, energy conditions.)

These are classical background only; the kinetic relaxation model, its covariance statement and all conservation identities are formulated and proved in `report.md` without relying on a theorem from these sources beyond standard definitions.

## B. Fractional calculus and special functions (standard tools)

- S. G. Samko, A. A. Kilbas, and O. I. Marichev, *Fractional Integrals and Derivatives: Theory and Applications*, Gordon and Breach, 1993. (Caputo/Riemann–Liouville operators, fractional integrals, Laplace-transform formulas.)
- I. Podlubny, *Fractional Differential Equations*, Academic Press, 1999. (Caputo–Volterra equivalence, Mittag-Leffler functions, Laplace transform formulas.)
- F. Mainardi, *Fractional Calculus and Waves in Linear Viscoelasticity: An Introduction to Mathematical Models*, Imperial College Press, 2010. (Mittag-Leffler relaxation, spectral representation of $E_\alpha(-t^\alpha)$.)
- K. Diethelm, V. Kiryakova, Y. Luchko, J. A. T. Machado, and V. E. Tarasov, *Trends, directions for further research, and some open problems of fractional calculus*, Nonlinear Dynamics **107** (2022), 3245–3270. DOI:10.1007/s11071-021-07158-9. (General Sonine calculus and initial-data issues.)
- A. N. Kochubei, *General fractional calculus, evolution equations, and renewal processes*, Integral Equations and Operator Theory **71** (2011), 583–600. DOI:10.1007/s00020-011-1918-8.
- Y. Luchko, *General fractional integrals and derivatives with the Sonine kernels*, Mathematics **9** (2021), 594. DOI:10.3390/math9060594.

The Mittag-Leffler identities used in Lemma 2.1 and the Stieltjes representation in Lemma 2.2 are also proved directly in `report.md`, so their use is self-contained.

## C. Prior accepted project inputs used as background (not duplicated)

The following project resources were consulted for notation, conventions and previously verified results. This report does not reprove them and does not claim them as new:

- `results/fractional_calculus_survey.tex`: definitions of Caputo/RL/Sonine operators, Mittag-Leffler asymptotics, warnings on fractional vector calculus and formal fractional Maxwell systems, and dimensional/scaling bookkeeping.
- `results/open_problem_7_2_findings.md` and its member reports under `.ultramath/smy2y9i43/`: general Sonine kernels, natural solution spaces for time-fractional equations, positivity/complete-monotonicity criteria, and the Caputo-versus-RL initial-data obstruction. In particular `.ultramath/smy2y9i43/m1/report.md` contains the CM criterion and RL obstruction for general Sonine relaxation.
- `results/open_problem_7_3_findings.md` and its member reports under `.ultramath/smy38lic5/`: typed kernel taxonomy, Mittag-Leffler waiting densities, complete Bernstein/Sonine relations, work passivity, and non-identifiability gauges. In particular `.ultramath/smy38lic5/m8/report.md` (Sonine $\leftrightarrow$ complete Bernstein/passive relaxation) and `.ultramath/smy38lic5/m5/report.md` (Mittag-Leffler waiting law and mechanism non-identifiability) were used as background.
- `results/friction_findings.pdf`: Caputo/RL initial-data defects, fractional internal-state relaxation, memory-state dimension, and passivity/complete-monotonicity discussion. The present report uses these as context for the proper-time versus laboratory-time and Caputo versus RL comparisons; it does not analyze friction laws or oscillator dynamics.

## D. Results proved in this report (new relative to the inputs above)

The following are proved in `report.md`:

1. **Proper-time Caputo relaxation on the relativistic mass shell.** Definition of (PT-C) on a general spacelike Cauchy hyperplane $\Sigma_{n,a}$ using the material derivative $D_s=(p\cdot\partial)/m$ along timelike geodesics, and explicit solution formula (3.2) by the Mittag-Leffler function.
2. **Positivity and complete monotonicity.** Lemma 2.1–2.2 and Theorem 3.1: the spectral density $K_\alpha>0$, $0<\phi_\alpha\le1$, strict monotonicity, $E_{\alpha,\alpha}(-(s/\tau)^\alpha)>0$, hence nonnegativity preservation for $0<\alpha\le1$.
3. **Covariant Cauchy-problem family and base-point obstruction.** Theorem 4.1 (Poincaré covariance when the Cauchy hyperplane transforms), Proposition 4.3 (Jüttner equilibria), and Proposition 4.4 (no local re-initialization of Caputo relaxation for $\alpha<1$).
4. **Finite propagation speed.** Theorem 5.1: domain of dependence and support inclusion inside the future light cone, despite the algebraic temporal tail.
5. **Energy conditions and Lagrangian relative entropy.** Proposition 6.1 (weak energy condition) and Theorem 6.2 (monotone decay of the Bregman relative entropy along characteristics, with explicit derivative (6.5)).
6. **Conservation no-go theorem.** Theorem 7.1 (exact divergence identities for $N^\mu$ and $T^{\mu\nu}$), Corollary 7.2 (strict negative divergence for positive perturbations, all $0<\alpha\le1$), Corollary 7.3 (explicit finite excess with exact decay formulas), and Corollary 7.4 (Mellin injectivity for radial compact sign-changing perturbations).
7. **RL initial layer and coordinate-time comparison.** Proposition 8.1 (RL proper-time relaxation has no bounded nontrivial nonnegative solution for $0<\alpha<1$; singular $s^{\alpha-1}$ layer), Proposition 8.3 (boost noncovariance of coordinate-time Caputo transport, including the exact initial-cusp contradiction), and the clock-ratio formula (8.19).
8. **Verification.** `verify_kinetic.py` and saved output `verify_output.txt` check the special-function identities, asymptotic coefficient, Caputo termwise identity, conservation defect, entropy monotonicity, RL singular layer, boost-failure asymptotics, clock ratio, and the Mellin transform positivity used in Corollary 7.4.

## E. Verification note

The numerical script uses `mpmath`, `numpy`, and `scipy.special.gamma`. It is a consistency check of the analytic formulas, not a substitute for the proofs in `report.md`. No web search was used for the derivations; all operator definitions, branch conventions and identities are stated explicitly in the report.
