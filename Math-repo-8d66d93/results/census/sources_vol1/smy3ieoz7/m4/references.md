# References and separation of classical from derived results

Literature search facilities were unavailable in this environment (the search providers returned payment errors). The citations below are standard classical references used as ingredients; I have not attempted a priority survey of fractional Klein–Gordon literature. All numbered theorems, propositions, corollaries and lemmas in `report.md` are proved there from these ingredients unless explicitly labeled classical.

## Classical / known ingredients

1. **Fractional Sobolev spaces and the Riesz fractional Laplacian.**
   E. Di Nezza, G. Palatucci, E. Valdinoci, *Hitchhiker's guide to the fractional Sobolev spaces*, Bull. Sci. Math. **136** (2012), 521–573.  
   Used for the Fourier definition of \((-\Delta)^{\alpha/2}\), its domain \(H^\alpha(\mathbb R^d)\), form domain \(H^{\alpha/2}(\mathbb R^d)\), and Plancherel/ Sobolev framework.

2. **Fourier analysis, Paley–Wiener–Schwartz theorem, stationary phase.**
   L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, 2nd ed., Springer, 1990.  
   E. M. Stein and G. Weiss, *Introduction to Fourier Analysis on Euclidean Spaces*, Princeton University Press, 1971.  
   Used for: a compactly supported distribution has an entire Fourier transform of exponential type; conversely, an entire Fourier transform of exponential type defines a compactly supported distribution; standard one- and multi-dimensional stationary phase with nondegenerate critical points.

3. **Self-adjoint operators, Stone's theorem, finite propagation for hyperbolic equations.**
   M. Reed and B. Simon, *Methods of Modern Mathematical Physics I: Functional Analysis*, Academic Press, 1980; *II: Fourier Analysis, Self-Adjointness*, Academic Press, 1975.  
   L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS, 2010.  
   Used for the functional-calculus/self-adjointness framework, strong continuity and Stone's theorem, and as background for the standard Klein–Gordon finite propagation at \(\alpha=2\) (reproved here by the Paley–Wiener converse).

4. **Fractional calculus / fractional diffusion-wave background.**
   S. G. Samko, A. A. Kilbas, O. I. Marichev, *Fractional Integrals and Derivatives: Theory and Applications*, Gordon and Breach, 1993.  
   F. Mainardi, *Fractional Calculus and Waves in Linear Viscoelasticity*, Imperial College Press, 2010 (fractional diffusion-wave equations and Mittag-Leffler functions; background only).  
   N. Laskin, *Fractional quantum mechanics and Lévy path integrals*, Phys. Lett. A **268** (2000), 298–305 (background mentioned in the project survey; not used as a premise here).

5. **Standard Klein–Gordon equation.**
   The free equation \(c^{-2}\partial_t^2\psi-\Delta\psi+(mc/\hbar)^2\psi=0\), its dispersion \(\omega=c\sqrt{|p|^2+\mu^2}\), and its finite propagation speed \(c\) are classical; the \(\alpha=2\) statements in the report are the standard case.

## Results derived in this report

The following are proved in `report.md` and are not attributed to the literature:

- **Lemma 1.1:** dimensional necessity of a scale \(\kappa_*\) for \(\alpha\ne2\), and the dimensionally consistent equation (KG\(_\alpha\)).
- **Theorem 2.1:** energy-space well-posedness, positive conserved energy, unitary propagator, and conserved indefinite charge for (KG\(_\alpha\)).
- **Proposition 2.2:** exact torus mode solution and energy.
- **Theorems 3.1–3.2:** exact dispersion and group velocity; the cases \(\alpha<1\), \(\alpha=1\), \(1<\alpha<2\), \(\alpha=2\); the exact maximum formula \(C(\alpha)\eta^{-(2-\alpha)/\alpha}\) and threshold \(\eta_c(\alpha)\).
- **Corollary 3.4:** non-analytic low-momentum expansion and the uniqueness of \(\alpha=2\) for the Lorentz-invariant dispersion.
- **Theorem 4.1 and its Paley–Wiener lemma:** non-compact support of the cosine propagator kernel for every \(0<\alpha<2\).
- **Corollary 4.2:** Paley–Wiener proof that \(\alpha=2\) has finite propagation speed \(c\).
- **Proposition 4.3:** stationary-phase algebraic tails outside the light cone in superluminal regimes.
- **Numerical checks:** `verify.py`, output in `verification_output.txt`.

No claim of novelty or priority is made for any of these results beyond their self-contained derivation here.
