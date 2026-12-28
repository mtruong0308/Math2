# References and provenance

This list separates (A) classical external tools used, (B) prior accepted project inputs consulted, and (C) results proved in this member report. No statement of literature priority is intended.

## A. Classical mathematical/statistical tools

1. **W. Feller**, *An Introduction to Probability Theory and Its Applications*, Vol. II, 2nd ed., Wiley (1971). Used for stable subordinators, Laplace exponents, characteristic functions, and the symmetric Karamata–Tauberian theorem quoted in Theorem 5.2.
2. **K. Sato**, *Levy Processes and Infinitely Divisible Distributions*, Cambridge University Press (1999). Standard support, positivity, and tail properties of stable subordinator densities.
3. **N. H. Bingham, C. M. Goldie, J. L. Teugels**, *Regular Variation*, Cambridge University Press (1987). Regular-variation/Tauberian constants used in Theorem 5.2 and Appendix B.
4. **S. Goldstein**, “On diffusion by discontinuous movements, and on the telegraph equation,” *Quart. J. Mech. Appl. Math.* 4 (1951), 129–156. Classical finite-speed telegraph process and telegraph equation.
5. **G. N. Watson**, *A Treatise on the Theory of Bessel Functions*, Cambridge University Press. Modified Bessel functions and the series normalization identity in Appendix A.
6. **I. M. Gel'fand and G. E. Shilov**, *Generalized Functions*, Vol. 1, Academic Press (1964). Distributional interpretation of the telegraph kernel deltas; used only as a standard reference for distributional operations.
7. **W. Rindler**, *Relativity: Special, General, and Cosmological*, 2nd ed., Oxford University Press (2006). Minkowski coordinates, Lorentz boosts, worldlines and the light-cone inequality $|x|\le ct$ used in Corollary 4.2 and Section 6.2.
8. **S. G. Samko, A. A. Kilbas, O. I. Marichev**, *Fractional Integrals and Derivatives: Theory and Applications*, Gordon and Breach (1993), and **A. A. Kilbas, H. M. Srivastava, J. J. Trujillo**, *Theory and Applications of Fractional Differential Equations*, Elsevier (2006). Standard Caputo/Riemann–Liouville distinction and time-fractional equations mentioned in the direct-versus-inverse clock discussion.
9. **M. M. Meerschaert and P. Straka**, “Inverse stable subordinators,” *Math. Model. Nat. Phenom.* 8 (2013). Standard background on inverse stable subordinators and their role in time-fractional equations; only the elementary support properties proved in Proposition 4.3 are used here.

These references are standard mathematical background; no claim is made that the specific relativistic interpretation or the results collected here appear there.

## B. Prior accepted project inputs consulted

1. `results/fractional_calculus_survey.tex` — especially the distinctions among Caputo, Riemann–Liouville, fractional Laplacian, direct stable subordination versus inverse stable subordination, and the warning that dimensional bookkeeping and mechanism-based definitions matter. The present report uses those distinctions in Sections 1.2, 6.3, and Appendix C.
2. `results/open_problem_7_2_findings.md`, `results/open_problem_7_3_findings.md` — prior project findings on fractional operators, memory kernels, and admissibility; consulted for notation and to avoid duplication. No theorem from those files is quoted verbatim here.
3. `results/friction_findings.pdf` — prior verified fractional friction/Sonine-kernel material; not used as a premise for the stochastic theorems below.

No committed files or the survey were modified.

## C. Results proved in this report

All numbered theorems/propositions below are proved in `report.md` from the definitions given there, except where a named standard Tauberian theorem is explicitly cited.

1. **Theorem 2.1**: exact telegraph kernel with finite support and exact characteristic roots.
2. **Theorem 3.1**: exact characteristic function after direct $\alpha$-stable subordination, with principal-branch convention.
3. **Proposition 3.2**: small-$k$ cusp $1-\phi(k)\sim \kappa t(c^2/(2\lambda))^\alpha |k|^{2\alpha}$.
4. **Theorem 3.3**: exact subordinated position kernel; strict positivity everywhere and normalization.
5. **Theorem 4.1**: positive mass outside every finite interval and, in particular, outside the future light cone $|x|\le ct$ for every $t>0$; exact lower bound (4.1).
6. **Corollary 4.2**: Lorentz-boost time-order reversal/no classical relativistic worldline interpretation.
7. **Proposition 4.3**: the inverse stable clock $E(t)=\inf\{u:S(u)>t\}$ also gives unbounded support at every $t>0$ (though with different tail behavior).
8. **Theorem 5.1**: exact moment criterion $\mathbb E|Y(t)|^p<\infty\iff 0<p<2\alpha$; variance always infinite; mean absolute displacement finite iff $\alpha>1/2$.
9. **Theorem 5.2**: exact tail asymptotic $\Pr(|Y(t)|>R)\sim K_{\alpha,\kappa,t}R^{-2\alpha}$ with explicit constant.
10. **Section 6.4**: exact amplitude degeneracy of far-tail data in $(\kappa,\lambda)$ at fixed $\alpha,t$.
11. **Appendices A–C**: self-contained Bessel normalization, moment/Tauberian constants, and dimensional restoration.

## D. What is not claimed

* No claim is made that these are the only possible relativistic stochastic models or that stable subordination is physically realized.
* No priority claim is made; the literature search was limited and the report is self-contained.
* The $3+1$ dimensional extension, proper-time worldline subordination, and finite-sample identifiability are explicitly left open in Section 8.
