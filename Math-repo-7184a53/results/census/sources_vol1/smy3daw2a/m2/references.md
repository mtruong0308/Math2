# References and provenance

This file separates (A) classical relativity and fractional-calculus background, (B) prior accepted project inputs consulted, and (C) results proved in this report. No literature-priority claim is made. Web search was attempted for this report but the search service returned HTTP 402 (payment required / unavailable), so the classical references below are standard textbook-level background rather than a claim of exhaustive literature coverage.

## A. Classical relativity and fractional-calculus background

### Classical special relativity and relativistic mechanics
- L. D. Landau and E. M. Lifshitz, *The Classical Theory of Fields* (Course of Theoretical Physics, Vol. 2), 4th ed., Pergamon/Butterworth-Heinemann. Special-relativistic kinematics, proper time, four-velocity, four-momentum and the mass-shell relation.
- H. Goldstein, C. P. Poole and J. L. Safko, *Classical Mechanics*, 3rd ed., Addison-Wesley. Relativistic Lagrangian/Hamiltonian mechanics and canonical momentum.
- Standard elliptic-integral tables/formulas (Abramowitz--Stegun; Gradshteyn--Ryzhik) for the complete elliptic integrals $K(k)$, $E(k)$ and the Jacobi functions $\operatorname{sn}$, $\operatorname{cn}$, $\operatorname{dn}$, including $\operatorname{sn}(z+K)=\operatorname{cn}(z)/\operatorname{dn}(z)$ and $\int_0^K\operatorname{sn}^2=(K-E)/k^2$.

### Fractional calculus and integral transforms
- S. G. Samko, A. A. Kilbas and O. I. Marichev, *Fractional Integrals and Derivatives: Theory and Applications*, Gordon and Breach, 1993. Riemann--Liouville and Caputo operators, composition $I^1 I^{1-\alpha}=I^{2-\alpha}$.
- A. A. Kilbas, H. M. Srivastava and J. J. Trujillo, *Theory and Applications of Fractional Differential Equations*, Elsevier, 2006. Definitions, Laplace transforms (1.2), Volterra equations with weakly singular kernels.
- I. Podlubny, *Fractional Differential Equations*, Academic Press, 1999. Caputo/RL initial conditions and Mittag-Leffler asymptotics.
- K. Diethelm, *The Analysis of Fractional Differential Equations*, Springer, 2010. Existence/uniqueness for Caputo initial-value problems and product-integration ideas.
- D. V. Widder, *The Laplace Transform*, Princeton University Press, 1941; G. Doetsch, *Introduction to the Theory and Application of the Laplace Transformation*, Springer, 1974. Bromwich inversion and Watson-type asymptotic lemmas (Appendix B).
- I. M. Gel'fand and G. E. Shilov, *Generalized Functions*, Vol. 1, Academic Press, 1964. Tempered distributions and analytic continuation; Riesz-type homogeneous distributions (used only for the Fourier transform of $|x|^{-\alpha}$ in (3.4), which is also a standard formula in the fractional-calculus literature).
- S. Bochner, *Lectures on Fourier Integrals*, Princeton University Press, 1959 (positive-definite kernels/Bochner theorem, underlying the positivity statement (3.3)).
- E. M. Stein and G. Weiss, *Introduction to Fourier Analysis on Euclidean Spaces*, Princeton University Press, 1971. Fourier transform of homogeneous distributions.

### Classical relativistic oscillator literature (background only)
- The relativistic harmonic oscillator defined by $H=\sqrt{m^2c^4+p^2c^2}+\frac12m\omega^2x^2$ is a standard textbook example of a nonlinear periodic relativistic system; its elliptic-function solution and amplitude-dependent period are classical. The exact proper-time $\operatorname{cd}$ parametrisation, the integral formula (2.9), and the detailed verification in this report are included for self-containedness and to fix normalisations; no priority claim is made.

## B. Prior accepted project inputs consulted

The following project files were read as background and are not modified by this report:

- `results/fractional_calculus_survey.tex` — definitions, warnings that coordinate-directed Riemann--Liouville/Caputo fractional vector calculus and formal fractional Maxwell systems are not a unique Lorentz-invariant replacement, and dimensional/scaling bookkeeping.
- `results/open_problem_7_2_findings.md` — Caputo/RL initial-data defects and fractional operator roles.
- `results/open_problem_7_3_findings.md` — related operator/initial-data findings.
- `results/friction_findings.pdf` / `results/friction_findings.tex` and `results/friction_findings_10page.tex` — Sonine kernels, passivity/complete monotonicity, non-identifiability gauges, and fractional oscillator calculations (periodic Weyl derivative, forced oscillators, energy identities in the nonrelativistic/compliant-contact setting).
- The prior archives `.ultramath/smy2y9i43/`, `.ultramath/smy38lic5/`, `.ultramath/smy3a7b4s/` were not used as targets; the present work does not duplicate their nonrelativistic friction/oscillator results. The relativistic potential frame, finite-amplitude elliptic solution, Caputo turning-point rebound and RL initial anti-dissipation are new to this report.

## C. Results proved in this report

All proofs are in `report.md`; the verification scripts and outputs are in `scripts/` and `outputs/`:

- Proposition 1.1: a nonconstant static harmonic potential necessarily selects a preferred inertial frame under Lorentz boosts.
- Proposition 2.1 and Theorem 2.2: exact proper-time Jacobi $\operatorname{cd}$ solution (2.6) and proper-time period (2.7).
- Theorem 2.3, Proposition 2.4, Proposition 2.5: exact laboratory period integral/elliptic formulas (2.9)--(2.10), strict frequency redshift, nonrelativistic and ultrarelativistic limits, triangular-wave limit, proper-time shrinkage (2.14).
- Proposition 3.1: exact energy identities for Caputo, RL and local damping.
- Theorem 3.2 and Corollary 3.3: positive-definite Caputo work form and cumulative passivity/global energy bound.
- Theorem 3.4: Caputo turning-point energy rebound for small $\lambda$, every $0<\alpha<1$.
- Theorem 3.6: RL singular initial force and immediate energy increase for every $\lambda>0$ when $x_0>0$.
- Proposition 3.8: strict monotone energy for local relativistic damping.
- Theorem 4.1: no characteristic roots in $\Re s\ge0$, global decay and exact algebraic tails of the linearised fractional oscillator.
- Proposition 4.3: order limits $\alpha\uparrow1$ and $\alpha\downarrow0$ for Caputo and RL derivatives.
- Proposition 5.1: rigorous small-amplitude convergence to the nonrelativistic fractional oscillator with $O(\sigma^2)$ error.
- Lemmas A.1--A.3 and B.1: Volterra well-posedness, continuous dependence, linear resolvent bound, and Laplace asymptotic lemma used in the proofs.

Verification files:
- `scripts/verify_symbolic.py` -> `outputs/verify_symbolic.txt`
- `scripts/verify_elliptic.py` -> `outputs/verify_elliptic.txt`
- `scripts/verify_energy.py` (with `scripts/fractional_solver.py`) -> `outputs/verify_energy.txt`
- `scripts/verify_linear_stability.py` -> `outputs/verify_linear_stability.txt`

Numerical outputs are diagnostic checks of the analytic identities and inequalities; they are not used as substitutes for proofs.
