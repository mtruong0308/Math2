# References and provenance: m1 / d8

This file separates (A) classical tools, (B) accepted inputs from the project's prior swarms, and (C) statements proved in this report. No literature-priority claim is made; a systematic web/literature audit was not attempted in this run.

## A. Classical tools used

1. **Fractional integrals, Caputo and Riemann–Liouville derivatives, initial data.**
   - K. Diethelm, *The Analysis of Fractional Differential Equations*, Lecture Notes in Mathematics 2004, Springer, 2010. DOI:10.1007/978-3-642-14574-2.
   - A. A. Kilbas, H. M. Srivastava, J. J. Trujillo, *Theory and Applications of Fractional Differential Equations*, Elsevier, 2006.
   - I. Podlubny, *Fractional Differential Equations*, Academic Press, 1999.
   - S. G. Samko, A. A. Kilbas, O. I. Marichev, *Fractional Integrals and Derivatives: Theory and Applications*, Gordon and Breach, 1993.
   - Project survey `results/fractional_calculus_survey.tex`, §§2–3, especially the definitions of \(I^\beta\), \(D_C^\alpha\), \(D_{\rm RL}^\alpha\), the initial-value discussion around eqs. (2.1)–(2.3) and (3.3)–(3.5), and the Laplace transform formulas.
   Tools used: the integral semigroup \(I^\alpha I^\beta=I^{\alpha+\beta}\), the identity
   \[
     D_{\rm RL}^\alpha x=D_C^\alpha x+x(0)t^{-\alpha}/\Gamma(1-\alpha)
     \quad(x\in AC[0,T]),
   \]
   the Caputo second fundamental theorem \(I^\alpha D_C^\alpha F=F-F(0)\), and the convolution representation of fractional integrals.

2. **Mittag–Leffler functions and Laplace transforms.**
   - R. Gorenflo, A. A. Kilbas, F. Mainardi, S. V. Rogosin, *Mittag-Leffler Functions, Related Topics and Applications*, 2nd ed., Springer, 2020. DOI:10.1007/978-3-662-61550-8.
   - Standard identities used: \(E_{\alpha,\alpha}(-x)\ge0\) for \(x\ge0\), the series definition of \(E_{\alpha,\beta}\), the derivative identity
     \[
       \frac{d}{dt}E_\alpha(-\lambda t^\alpha)=-\lambda t^{\alpha-1}E_{\alpha,\alpha}(-\lambda t^\alpha),
     \]
     the Laplace pair \(\mathcal L\{t^{\alpha-1}E_{\alpha,\alpha}(-\lambda t^\alpha)\}(s)=1/(s^\alpha+\lambda)\) for \(\Re s>0\), and the short/long-time asymptotics
     \[
       E_\alpha(-x)=1-\frac{x}{\Gamma(1+\alpha)}+O(x^2)\quad(x\downarrow0),
       \qquad
       E_\alpha(-x)=\frac1{x\Gamma(1-\alpha)}+O(x^{-2})\quad(x\to\infty).
     \]
   These are classical; the report's proofs reduce the friction statements to them rather than re-deriving the special functions.

3. **Linear systems / finite-dimensional realization.**
   - Standard scalar Kalman state-space realization theory: a proper rational transfer function has a finite-dimensional realization and the transfer function of a finite-dimensional linear time-invariant state equation is rational. This is used only in Theorem 5.2; a self-contained partial-fraction proof sketch is included there.

4. **Convex analysis (only for the one-dimensional Stribeck remark).**
   - In one real variable, a maximal monotone graph is the subdifferential of a closed proper convex function; the elementary fact that a non-monotone graph is not a subdifferential is used in Proposition 6.1. No deep convex-analysis theorem is needed.

## B. Accepted prior inputs used (not re-proved as new)

1. **Open Problem 7.2/7.3 project inputs.**
   - `results/open_problem_7_2_findings.md` and `results/open_problem_7_2_second_wave_findings.md`: definitions and verified facts for Sonine kernels, fractional integrals/derivatives on finite intervals, Mittag–Leffler relaxation, and the distinction between Caputo and RL boundary data.
   - `results/open_problem_7_3_findings.md`: the typed kernel taxonomy; in particular the accepted P73-1 (m1) result that nonzero locally integrable causal kernels satisfying nontrivial dilation covariance are exactly power kernels \(k(t)=C t^{\alpha-1}\); and the general Sonine/admissibility dictionary.
   - `results/fractional_calculus_survey.tex`: background definitions and the formulation of the physical-admissibility/identifiability open problems. This report does not modify the survey.

2. **Specific prior result cited in Remark 3.4.**
   - `.ultramath/smy38lic5/m1/report.md` (P73-1, accepted): dilation covariance rigidity for causal additive kernels. The proof is not repeated here; it is quoted only to identify the power kernels in Theorem 3.3 as the unique scale-covariant linear hereditary laws. The bidegree table and the comparison with R4/R5 are new in this report.

3. **Prior member reports consulted for context only.**
   - `.ultramath/smy2y9i43/m1/report.md` (Sonine well-posedness and Mittag–Leffler classification) and the syntheses above. No theorem of the present report depends on an unverified statement from another member directory.

## C. Results proved in this report

All numbered statements in `report.md` are derived here from the definitions in §1 and the classical facts in part A. In particular:

- **Theorem 2.1 / Corollary 2.2:** Caputo–RL dictionary \(D_{\rm RL}^\alpha x=D_C^\alpha x+x_0t^{-\alpha}/\Gamma(1-\alpha)\); initial-mode consequences; non-summability of the Caputo kernel and the distinction between Caputo and RL rest trajectories.
- **Lemma 3.2 / Theorem 3.3:** exact time-rescaling laws for fractional integrals, Caputo derivatives on displacement and on velocity, and the resulting bidegree classification \((m,d)\) of the basic constitutive laws.
- **Theorem 4.1:** Volterra/Mittag–Leffler solution of the fractional internal relaxation law, kernel \(k_{\alpha,\lambda}=t^{\alpha-1}E_{\alpha,\alpha}(-\lambda t^\alpha)\) and its Laplace symbol.
- **Theorem 4.2:** exact step response \(F=(cv_0/\lambda)(1-E_\alpha(-\lambda t^\alpha))\), short/long-time asymptotics, \(\lambda\downarrow0\) and \(\lambda\to\infty\) limits, and exact boundary layer.
- **Theorem 4.3:** exact scaling law \(\mathcal F_{\lambda,c}(T_\tau v)=\tau^\alpha\mathcal F_{\lambda\tau^\alpha,c}(v)(\cdot/\tau)\) and proof that R4 has no fixed time-scale degree.
- **Theorem 4.4:** non-equivalence of the four placements of fractional calculus by Laplace endpoint exponents; no finite exponential-sum representation of R4.
- **Theorem 5.2:** rational-transfer criterion for finite-dimensional linear Markov realization and the no-go for power kernels and R4.
- **Proposition 6.1:** explicit non-monotone, pointwise dissipative Stribeck law with two steady sliding velocities at the same applied force.
- **Proposition 7.1:** fractional filtering of Coulomb friction has time-scale degree \(\alpha\), so rate-independence is not inherited.

## D. Verification files

- `verify_taxonomy.py`: 40-digit `mpmath` script.
- `verify_output.txt`: saved output of the script. It checks the dictionary formula (2.1), the scaling identities of §3, the FIRE formulas and limits of §4, the Stribeck roots/monotonicity of §6, and the finite-interval kernel integral identity of §4. Numerical agreements are listed in the output.
