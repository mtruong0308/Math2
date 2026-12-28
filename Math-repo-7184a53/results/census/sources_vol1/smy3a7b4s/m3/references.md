# References and provenance for `m3` (swarm `smy3a7b4s`, direction `d6`)

This file separates (A) classical tools and standard background, (B) prior
accepted inputs of the project used as inputs (not re-proved), and (C)
results proved in this report.  No literature-priority claim is made for the
results in (C).

## A. Classical tools and standard background

These are standard results used inside the proofs; no novelty is claimed.

1. **Fourier series, Parseval, and Wirtinger/Poincaré inequality on the
   circle.** Used in Lemma 1.1 and Lemma 2.3.  Standard; see any textbook on
   Fourier analysis or Sobolev spaces on the circle.
2. **Periodic/whole-line Weyl fractional derivative and its Fourier
   multiplier $(i\xi)^\alpha$.**  The convention and the distinction between
   Caputo, Riemann–Liouville, and Weyl derivatives are recalled in
   `results/fractional_calculus_survey.tex`, §2.2 (especially the paragraph
   "Weyl, Hadamard, and Hilfer forms") and in the classical references cited
   there: S. G. Samko, A. A. Kilbas, O. I. Marichev, *Fractional Integrals
   and Derivatives* (1993); A. A. Kilbas, H. M. Srivastava, J. J. Trujillo,
   *Theory and Applications of Fractional Differential Equations* (2006);
   I. Podlubny, *Fractional Differential Equations* (1999).
3. **Bagley–Torvik and fractional Kelvin–Voigt oscillator models.**  The
   survey `results/fractional_calculus_survey.tex`, §6.1 ("Viscoelasticity and
   hereditary mechanics") gives the springpot law
   $\sigma=E_0\tau^\alpha\,{}^CD_{0+}^\alpha\varepsilon$, the
   storage/loss moduli, and the Bagley–Torvik equation
   $Ay''+B\,{}^CD_{0+}^{3/2}y+Cy=f$; original references recorded there are
   R. L. Bagley and P. J. Torvik, *J. Rheology* **27** (1983), 201–210;
   *J. Rheology* **30** (1986), 133–155; P. J. Torvik and R. L. Bagley,
   *J. Appl. Mech.* (1984).  The present report uses only the linear
   constant-coefficient structure and adds a periodic nonlinear velocity
   friction term.
4. **Brouwer degree and homotopy invariance; Galerkin method.**  Standard
   finite-dimensional topological degree and compactness arguments used in
   Theorem 2.3.  Reference: any standard text on nonlinear functional
   analysis (e.g. Deimling, *Nonlinear Functional Analysis*).
5. **Analytic implicit-function theorem in Banach spaces.**  Used in
   Theorem 5.1.  Standard (e.g. Dieudonné, *Foundations of Modern
   Analysis*; or Zeidler, *Nonlinear Functional Analysis*, Vol. I).
6. **Sobolev embedding in one dimension.**  $H^1_T\subset C_T$,
   $H^2_T\subset C^1_T$ and compactness of $H^2_T\hookrightarrow C^1_T$ and
   $H^2_T\hookrightarrow H^s_T$ ($s<2$) are standard (e.g. Brezis, *Functional
   Analysis, Sobolev Spaces and Partial Differential Equations*, Ch. 8).
7. **Mittag–Leffler functions and complete monotonicity.**  Mentioned only as
   background in the comparison with the survey; not needed for the proofs
   here.  References recorded in the survey include Gorenflo–Kilbas–Mainardi–
   Rogosin (2014) and Mainardi (2010).

## B. Prior accepted project inputs (used, not re-proved)

1. **`results/fractional_calculus_survey.tex`** — definitions of
   Caputo/RL/Weyl derivatives, springpot storage/loss moduli, Bagley–Torvik
   equation, physical-admissibility discussion.  Used as background and
   notation; the periodic Weyl operator used here is defined explicitly in
   §1.2 so the report is self-contained.
2. **`results/open_problem_7_2_findings.md`** — synthesis of the accepted
   Sonine-kernel results (Sonine pairs, fundamental theorems and boundary
   defects, complete-monotone/complete-Bernstein criteria, non-CM passive
   kernels, asymptotics, operator theory on finite intervals and half-line,
   nonlinear IVP well-posedness for general fractional derivatives).  We use
   this as the project's verified Sonine context; in particular the
   observation that the power pair $(h_\alpha,h_{1-\alpha})$ is the
   Sonine/Caputo pair, the complete-monotonicity/Stieltjes criteria, and the
   distinction between finite-interval Caputo/Riemann–Liouville boundary
   data and whole-line/translation-invariant operators.
3. **`results/open_problem_7_3_findings.md`** — synthesis of kernel classes,
   physical mechanisms, identifiability/non-identifiability, discrete
   analogues, and admissibility dictionary.  Used only as context for the
   distinction between power-law memory, distributed lag, and periodic
   multipliers; not re-proved.
4. **Accepted member reports in `.ultramath/smy2y9i43/`,
   `.ultramath/smy35jsbx/`, `.ultramath/smy35ojjf/`,
   `.ultramath/smy38lic5/`.**  These are the earlier accepted investigations
   summarized in items 2–3.  No statement from an individual report is used
   as a black box in the present proofs; where the present report touches the
   same objects (power Sonine kernels, complete monotonicity/passivity) it
   either cites the synthesis above or gives a self-contained periodic
   Fourier argument.

## C. Results proved in this report

All numbered statements in `report.md` are proved there.  In particular:

1. **Lemma 1.1** (periodic Fourier identities, including
   $\int(D_T^\alpha f)f'\ge0$ for $0\le\alpha\le2$),
   **Lemma 1.3** (ellipticity and invertibility of $L_\alpha:H_T^2\to L_T^2$).
2. **Remark 1.2** (Caputo derivative of a periodic cosine is not periodic;
   exact formula (1.7)).
3. **Proposition 2.1** (exact energy–dissipation identity for every
   $H^2$ periodic solution), **Lemma 2.3** (a priori estimates).
4. **Theorem 2.3** (existence of $H^2$ periodic solutions for continuous,
   pointwise dissipative, linearly growing $g$; existence of
   $T/2$-antiperiodic solutions for odd $g$, by Galerkin/Brouwer degree),
   **Theorem 2.4** (uniqueness and stability in forcing amplitude),
   **Theorem 2.5** (antiperiodicity and zero mean for odd friction under
   uniqueness).
5. **Proposition 3.1** (exact linear periodic response and cycle work),
   **Proposition 3.2** (exact rational counterexample to monotonicity of
   cycle work in $\alpha$: values $1/13,5/13,5/17$),
   **Proposition 3.3** (order-zero resonance: blow-up as $\alpha\downarrow0$,
   non-existence at the exact Weyl order $0$, failure of the naive
   $D_T^0=0$ replacement).
6. **Theorem 4.1** (continuity in $\alpha$ on $[0,2)$ in the uniqueness
   class).
7. **Theorem 5.1** (analytic perturbation for $g(v)=\varepsilon v^3$,
   exact third-harmonic coefficient), **Corollary 5.2** (failure of
   first-harmonic balance, quantitative third harmonic, numerical
   verification), **Proposition 5.3** (general $C^2$ smooth perturbation and
   mean-displacement expansion), **Corollary 5.4** (rigorous nonzero mean
   displacement for asymmetric dissipative friction).
8. **Proposition 6.1** (convex potential iff monotone; dissipativity does not
   imply monotonicity; exact Stribeck surrogate
   $h_c(v)=cv+v/(1+v^2)$ with monotonicity threshold $c=1/8$),
   **Remarks 6.2–6.3** (applications and non-odd mean displacement).

## D. Verification scripts and saved outputs

- `verify_linear.py`, output `verify_linear_output.txt`: symbolic exact
  rational values of Proposition 3.2; quadrature verification of energy
  identity; order-zero amplitude table; positivity of the Caputo integral
  (1.7); derivative of the Stribeck surrogate.
- `verify_nonlinear.py`, output `verify_nonlinear_output.txt`: Fourier
  collocation solution of the nonlinear problem (5.1), comparison of the
  third-harmonic amplitude with (5.7) for several $\varepsilon$ (relative
  error proportional to $\varepsilon$; error/$\varepsilon^2$ constant),
  energy-identity residual, vanishing of even modes for odd $g$, and a
  bounded monotone $\tanh$ friction check.

No claims of literature priority are made for the results in C.  Classical
background is separated from them in A/B above.  What remains open is listed
in `report.md`, §7.3.
