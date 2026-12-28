# References and provenance for m6

No literature-priority claim is made. Web search returned a payment/availability error during this run, so all external attributions below are to standard, well-known mathematical frameworks and to the project's local inputs; every theorem used in `report.md` is proved there directly.

## 1. Classical relativity, distributions, and fractional tools (background)

These are standard frameworks rather than claims of priority:

1. **Marcel Riesz**, classical work introducing the Riesz distributions and fractional powers of the wave operator / Riesz potentials. The family \(R_z\), its support on the future cone, and the convolution semigroup are classical Riesz-distribution theory.
2. **I. M. Gel'fand and G. E. Shilov**, *Generalized Functions*, Vol. 1: Properties and Operations. Standard treatment of homogeneous distributions, Fourier transforms, and distributions supported in cones.
3. **L. Schwartz**, *Théorie des distributions*. Standard support theorem: a distribution supported at one point is a finite sum of derivatives of a Dirac mass.
4. **S. G. Samko, A. A. Kilbas, and O. I. Marichev**, *Fractional Integrals and Derivatives: Theory and Applications*; **A. A. Kilbas, H. M. Srivastava, and J. J. Trujillo**, *Theory and Applications of Fractional Differential Equations*. Standard definitions and transforms for Riemann–Liouville, Caputo, and Weyl derivatives.
5. **N. Wiener / Paley–Wiener and Vladimirov tube-domain theory** for Laplace transforms of cone-supported distributions (the elementary future-tube uniqueness used in §3).
6. **G. N. Watson**, *A Treatise on the Theory of Bessel Functions*; **M. Abramowitz and I. A. Stegun**, *Handbook of Mathematical Functions*. Standard Bessel equations and large-argument asymptotics used in §7.

## 2. Prior accepted project inputs consulted

1. `results/fractional_calculus_survey.tex`, especially the definitions and warnings in §§2–4 and §8 on:
   - the non-uniqueness and frame dependence of coordinate-directed fractional vector calculus;
   - the distinction between Riemann–Liouville and Caputo initial data;
   - dimensional bookkeeping and the warning that formal fractional Maxwell systems are not a canonical Lorentz-invariant replacement.
2. `results/open_problem_7_2_findings.md`, `results/open_problem_7_3_findings.md` (synthesis of earlier accepted swarms `smy2y9i43` and `smy38lic5`): used only as background on Sonine kernels, finite-interval composition defects, and kernel classes. Nothing in those reports is duplicated here as a target.
3. Prior archives `.ultramath/smy2y9i43/`, `.ultramath/smy38lic5/`, `.ultramath/smy3a7b4s/` were available as project inputs; this report's relativistic Laplacian/light-cone results do not overlap their targets.

## 3. Results proved in this report

The following are proved directly in `report.md` and checked in the accompanying scripts:

1. **Even-kernel causality no-go (Theorem 2.1):** a real, even, Lorentz-invariant convolution kernel supported in the future cone must be supported at the origin, hence is a finite derivative of \(\delta\).
2. **Corollaries on \(|k^2|^\alpha\), \(|k^2-m^2|^\alpha\), and causal self-adjointness (Corollaries 2.2–2.3).**
3. **Coordinate fractional Laplacian/time-axis boost witness (Proposition 2.4)** and **Lorentz-invariant positive-energy dispersion classification (Proposition 2.5).**
4. **Riesz family analytic continuation, Laplace transform, recursion, and semigroup (Lemmas 3.1–3.2).**
5. **Explicit \(1+1\) and \(3+1\) causal fractional kernels (Theorem 4.1 / §4).**
6. **Positivity threshold in \(3+1\) and positivity in \(1+1\) (Theorem 5.1).**
7. **Support/Huygens classification and tail asymptotics (Theorem 5.3 and equations (5.6)–(5.7)).**
8. **Nonlocality of every noninteger fractional positive power of \(\Box\) (Theorem 6.1).**
9. **Exact massive Klein–Gordon retarded propagators in \(1+1\) and \(3+1\), and oscillatory tail asymptotics (Propositions 7.1–7.2, equations (7.3)–(7.4)).**
10. **Covariant initial-data discussion and identifiability/open-problem map (§§8–10).**

## 4. Verification artifacts in this member directory

- `.ultramath/smy3daw2a/m6/verify_riesz.py` and `verify_riesz_output.txt`
- `.ultramath/smy3daw2a/m6/verify_kg.py` and `verify_kg_output.txt`
- `.ultramath/smy3daw2a/m6/verify_frames_branches.py` and `verify_frames_branches_output.txt`

All numerical quadrature checks use a compactly supported nonnegative test function supported strictly inside the future cone, so no singular analytic-continuation integral is evaluated numerically.
