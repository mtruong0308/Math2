# References and provenance for m8 (d5)

This file separates (i) classical tools used without re-proving, (ii) prior accepted project inputs, and (iii) results proved in this report. No literature-priority claim is made; web search was not needed for the self-contained proofs below.

## 1. Classical tools

- Grünwald–Letnikov finite-difference derivatives and the binomial-weight generating functions \((1-z)^{\pm\alpha}\): standard fractional-calculus background summarized in `results/fractional_calculus_survey.tex`, §§3–4 and §6.1 (e.g. Podlubny, *Fractional Differential Equations*; Diethelm, *The Analysis of Fractional Differential Equations*; Kilbas–Srivasatava–Trujillo, *Theory and Applications of Fractional Differential Equations*).
- L1/GL time discretization, convolution structure and numerical caveats at fractional initial singularities: `results/fractional_calculus_survey.tex`, §6.1 and references therein (Diethelm, Garrappa, Stynes; Lubich's convolution quadrature; Jiang et al. sum-of-exponentials).
- Discrete convolution/Toeplitz quadratic forms, Parseval's identity on the unit circle, and the positive-real (passivity) criterion: standard Fourier/Toeplitz and linear-systems passivity theory; the continuous-time analogue used in this project is the work-passivity criterion of P73-8. We give a direct finite-sequence proof in Theorem 2.1, so no external theorem is relied on beyond finite Fourier/Parseval and trigonometric approximation.
- Beta/Gamma integral and Hausdorff moment representation: standard beta integral \(B(n+\beta,1-\beta)=\Gamma(n+\beta)\Gamma(1-\beta)/\Gamma(n+1)\). Both the probability normalization and the moment identity (3.3) are verified directly in the report.
- Maximal-monotone subdifferentials of convex one-dimensional functions, Moreau proximal maps, and incremental minimization: standard convex analysis (Moreau; Rockafellar). The explicit soft-threshold formula (5.5) is proved directly.
- Discrete-time leaky-integrator storage/dissipation identities and positive-real/Onsager interpretations: standard network-passivity reasoning. Proposition 6.1 proves the finite modal case algebraically; Corollary 2.2 reduces scalar work to the Hermitian symbol.

## 2. Prior accepted project inputs used (not re-proved as new results)

- `.ultramath/smy38lic5/m6/report.md` (P73-6): discrete GL/Sonine pair
  \(h_n^{(\alpha)}=\binom{n+\alpha-1}{n}\), \(d_n^{(\alpha)}=(-1)^n\binom{\alpha}{n}\); generating-function semigroups
  \(h^{(\alpha)}*h^{(\beta)}=h^{(\alpha+\beta)}\),
  \(d^{(\alpha)}*h^{(\alpha)}=\delta_0\), signs \(d_n^{(\alpha)}<0\) for \(n\ge1,0<\alpha<1\), and the discrete fundamental identities. Used in §1.
- `.ultramath/smy38lic5/m8/report.md` (P73-8): continuous work-passivity criterion via nonnegative loss/real part of the transfer function, discrete transfer remark, and complete-monotone/Hausdorff sufficient class. Our Theorem 2.1 is the finite-energy discrete counterpart; our Beta-mixture proof and finite-memory storage proposition give additional exact structure.
- `results/open_problem_7_2_findings.md` and `results/open_problem_7_3_findings.md`: conventions for Sonine kernels on finite intervals, physical admissibility, mechanism classes, and the summary that discrete CM/Hausdorff sequences satisfy discrete work passivity. Used as context, not reproved.
- `results/fractional_calculus_survey.tex`: definitions of Caputo/RL/GL operators, L1/GL discretization, viscoelastic hereditary laws, and Open Problems on physical admissibility and numerical validation.

## 3. Results proved in this report

1. **Theorem 2.1 and Corollary 2.2:** exact discrete work-passivity criterion for causal convolution kernels, including the matrix/Hermitian-symbol version and lack of visibility of gyroscopic/antisymmetric parts in scalar work.
2. **Theorem 3.1:** strict passivity of the discrete GL/Sonine fractional damper for every \(0<\alpha<1\), with the exact coercive bound
   \(W(w)\ge \frac12\|w\|_2^2\); proof via the Beta\((\beta,1-\beta)\) mixture of leaky filters; exact unit-circle real-part formula.
3. **Corollary 3.2:** exact decomposition of the RL and Caputo discrete derivatives with nonzero initial displacement; arbitrary sign of the boundary cross-work.
4. **Section 4 counterexamples:**
   - explicit-lag omission of the current memory coefficient gives work \(-1/2\) on an out-and-back path where the full damper gives \(+3/2\);
   - naive RL at \(x_0=20,x_1=19,x_2=20\) gives work \(-1\) whereas Caputo gives \(+3/2\);
   - positive three-term truncation of the Sonine kernel at \(\alpha=1/20\) gives negative symbol value \(-307/6400\) at \(\cos\theta=-1/4\), global minimum \(-1499/31200\), explicit finite input with exact work \(-72/25\), and an exact passive instantaneous correction \(\delta=1499/31200\).
5. **Theorems 5.1–5.2:** unique solvability (explicit proximal/soft-threshold update) and exact discrete energy identity for backward-Euler fractional oscillator with full-memory Caputo damper and set-valued Coulomb friction; unconditional bound \(E_N\le E_0\) for unforced motion and \(E_N\le E_0+k^{-1}\sum g_n^2\) when forced.
6. **Proposition 6.1 and Corollary 6.2:** explicit positive storage and local dissipation identity for finite nonnegative modal memory filters; Beta-mixture interpretation of \(h^{(\beta)}\), which supplies an explicit infinite continuum of memory states and gives a second proof of strict passivity.

## 4. Items not claimed / left unverified

- We do not claim literature priority for any of these statements; classical passivity, GL discretization, beta-integral and proximal-map ingredients are standard.
- We did not run a web priority search; all proofs are self-contained or use the listed classical algebra.
- Convergence of the nonlinear implicit scheme as \(\tau\to0\), long-time decay of \(E_N\) under fractional memory, complete storage realizations for arbitrary positive-real kernels, nonmonotone Stribeck/rate-state updates, and higher-order \(\alpha>1\) are explicitly left open in §7 of `report.md`.
- Numerical outputs are tolerance-checked illustrations only; exact rational identities (lagging, RL boundary, truncation/work \(-72/25\), correction \(\delta\)) are verified with `fractions.Fraction` in `verify_discrete_friction.py`.
