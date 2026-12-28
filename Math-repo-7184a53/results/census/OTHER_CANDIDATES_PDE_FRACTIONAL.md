# Fractional calculus and PDE — the uncensused volume I (`fractional_pde_findings`) — 8 accepted reports, 59 theorem-type statements (27 Dec 2026)

The corpus census (`results/census/`, 434 `swarm_*/report.md` reports under `results/*/`) **does not cover**
the compiled volume I `results/fractional_pde_findings.tex`
— *Fractional Calculus and Partial Differential Equations: Verified Findings* — whose eight accepted reports of swarm `smy3j7b6h` live only in the companion
`.ultramath/smy3j7b6h/m1..m8/report.md` (read-only copies in `results/census/sources_vol1/smy3j7b6h/`).
The census volumes of this programme start at `_ii`. This book is therefore an uncensused pool of candidate theorems.

The same programme's censused volumes `fractional_pde_findings_ii`–`_vii` hold another 47 reports, 120 items, 84 candidate-new (none yet priority-audited; `B07-10` and `B07-16` are on the tier-3 shortlist of `STRONG_CANDIDATES.md`).

## Parts

| part | member | title | theorem-type statements | proofcheck package |
|---|---|---|---:|---|
| I | m8 | Critical-order boundary dichotomy for fractional Dirichlet Laplacians on an interval | 4 | none |
| II | m3 | Zero crossing, transient energy growth, and non-compact support for time-fractional diffusion-wave equations of order $1<\alpha<2$ | 10 | none |
| III | m7 | Exact fractional obstacle solution and a sharp critical-order no-go theorem in one dimension | 5 | PDE-1 |
| IV | m1 | Time-fractional Caputo spectral heat equation on an interval | 8 | PDE-2 |
| V | m6 | Space-fractional wave and Klein–Gordon equations: sharp propagation, tail and moment thresholds | 9 | none |
| VI | m2 | Bessel-tempered fractional heat equations: exact subordination, sharp exponential tails, moments and spectral thresholds | 10 | PDE-3 |
| VII | m4 | Sharp restricted fractional Hardy inequalities on half-spaces | 7 | none |
| VIII | m5 | Sharp modulational spectral threshold at $\alpha=1$ for plane waves of the defocusing space-fractional cubic Schrödinger equation | 6 | none |
| **total** | | | **59** | |

`none` = no `results/proofcheck/` package exists for this report; the reports are accepted in the companion
swarm (8/8 directions solved) but have **not** been screened individually in this project.

## Headline verified results (from the volume's *Findings at a glance*)

- **Part I (m8)** — Exact comparison at the critical order $s=1/2$ on $(-1,1)$ with constant forcing: integral fractional Dirichlet Laplacian has the algebraic solution $u_I=\sqrt{1-x^2}$ with $\sqrt{2\delta}$ boundary behaviour, the spectral one has a series solution with $(2/\pi)\delta\log(1/\delta)$ boundary layer; exact centre values/means/norms; zero-extension Sobolev thresholds $1$ and $3/2$.
- **Part II (m3)** — Mittag-Leffler kernel $E_\alpha(-x)$ for $1<\alpha<2$: positive at $0$, eventually negative, first zero $x_c(\alpha)$ with limits $+\infty$ as $\alpha\downarrow1$ and $\pi^2/4$ as $\alpha\uparrow2$; exactly three positive zeros at $\alpha=3/2$; first Dirichlet mode loses positivity; transient energy growth; failure of finite propagation.
- **Part III (m7)** — Quadratic obstacle $\varphi_{A,R}=A(R^2-x^2)_+$: for $0<s<1/2$ the exact decaying solution has contact interval $[-a,a]$, $a=R\sqrt{1-2s}$, source density $\propto(a^2-y^2)^{1-s}$; for every $1/2\le s<1$ no continuous decaying solution with finite compact nonnegative source exists.
- **Part IV (m1)** — Caputo spectral heat equation on $(0,\pi)$: exact Mittag-Leffler mode; $t^{\alpha/2}\partial_x U_\alpha(t,0+)\to1/\Gamma(1-\alpha/2)$; gradient uniformly bounded in $L^1$ but blows up in every $L^p$, $p>1$, with exact constants; the flow gains exactly one power of the Dirichlet Laplacian (sharp $H^{3/2}$ threshold); Caputo vs Riemann–Liouville exact identity.
- **Part V (m6)** — Space-fractional wave/Klein–Gordon: finite propagation at $s=1$, fails for every $0<s<1$ including resonant times; fundamental kernels have exact tails $K_s\sim\frac12 A_{d,s}t^2|x|^{-d-2s}$, $L_s\sim\frac16 A_{d,s}t^3|x|^{-d-2s}$; sharp absolute-moment threshold.
- **Part VI (m2)** — Bessel-tempered $L_{\lambda,s}=(\lambda^2-\Delta)^s-\lambda^{2s}$: positive Gaussian-mixture kernel; sharp exponential tail $e^{-\lambda r}r^{-(d+1)/2-s}$; all moments finite for $\lambda>0$, $\int e^{b|x|}p<\infty$ exactly for $b<\lambda$, at $b=\lambda$ iff $s>(d-1)/2$; untempered polynomial tail and moment transition at $\lambda=0$.
- **Part VII (m4)** — Sharp restricted fractional Hardy inequality on a half-space: exact ground state $h_s=x_{d,+}^{s-1/2}$, sharp dimension-free constant $\Gamma(s+\frac12)^2/\pi$, no nonzero extremizer; explicit family attains the constant asymptotically; endpoint values $C_+(0+)=1$, $C_+(1/2)=1/\pi$, $C_+(1-)=1/4$.
- **Part VIII (m5)** — Fractional cubic NLS plane waves: closed-form Bogoliubov discriminant $\Delta=S(S+4A^2)$, $S=|k+m|^\alpha+|k-m|^\alpha-2|k|^\alpha$; for $\alpha>1$ every nonzero mode is bounded; at $\alpha=1$ modes $0<|m|\le|k|$ are Jordan blocks with linear growth; for $0<\alpha<1$ exponential instability; sharp $\alpha=1$ dichotomy on the torus and on $\mathbb R^d$.

## Suggested starting points (my judgement; not a ranked wave list)

Most distinctive unproofchecked statements, by part (verify against `results/proofcheck/` before re-auditing):

- **I / m8** — Theorem 2.2 (spectral fractional Laplacian exact series and logarithmic boundary layer) — the $(2/\pi)\delta\log(1/\delta)$ term is a sharp boundary-layer law.
- **I / m8** — Theorem 4.2 (sharp regularity dichotomy, zero-extension Sobolev thresholds 1 vs 3/2).
- **II / m3** — Theorem 3.4 (computer-assisted exact zero count at $\alpha=3/2$: exactly three positive zeros of $E_\alpha(-x)$).
- **II / m3** — Theorem 4.1 (sharp first loss of nonnegativity for the first Dirichlet mode) and Theorem 5.1 (energy growth after the zero crossing).
- **II / m3** — Theorem 6.4 (instantaneous loss of compact support; failure of finite propagation).
- **V / m6** — Theorem 3 (no finite propagation for every $0<s<1$) and Theorem 4 (exact fundamental-solution tails).
- **V / m6** — Theorem 5 (sharp absolute-moment threshold) and Theorem 6 (exact centre of mass above $s=1/2$).
- **VII / m4** — Theorem 5 (sharp restricted fractional Hardy inequality on half-spaces) with Theorem 6 and Corollary 7 (sharpness, non-attainment, endpoint failure).
- **VII / m4** — Proposition 9 (exact endpoint and $s=1/2$ values).
- **VIII / m5** — Theorem 2.4 (sharp $\alpha=1$ dichotomy on the torus) and Theorem 2.6 (Euclidean contrast: no positive amplitude threshold in the concave range).
- **VIII / m5** — Proposition 2.2 (closed-form Bogoliubov discriminant) and Proposition 2.7 (explicit Jordan and exponential solutions).
- **III/IV/VI / m7/m1/m2** — the proofcheck packages PDE-1/PDE-2/PDE-3 verified the candidate packages, but the remaining theorem-type statements in these reports have not been individually audited.

## Theorem-type statement inventory (automated heading scan)

Extracted from the report headings (`### Theorem …` and bold `**Theorem …**` paragraphs; lemmas, remarks, definitions and proofs omitted).
This is a screening-level inventory, not a priority verdict; a title containing `classical` is flagged as serving a classical input/identity.

### Part I — m8 — Critical-order boundary dichotomy for fractional Dirichlet Laplacians on an interval

- Theorem 2.1 (Integral fractional Laplacian: explicit algebraic solution)
- Theorem 2.2 (Spectral fractional Laplacian: exact series and logarithmic boundary layer)
- Proposition 3.1
- Theorem 4.2 (Sharp regularity dichotomy)

### Part II — m3 — Zero crossing, transient energy growth, and non-compact support for time-fractional diffusion-wave equations of order $1<\alpha<2$

- Theorem 2.2 (exact spectral solution)
- Corollary 2.3 (initial-layer exponent)
- Proposition 3.3 (first loss of positivity of the scalar kernel)
- Theorem 3.4 (computer-assisted exact zero count at $\alpha=3/2$)
- Theorem 4.1 (sharp first loss of nonnegativity for the first Dirichlet mode)
- Proposition 4.2 (eventual sign with nonzero initial velocity)
- Theorem 5.1 (energy growth after the zero crossing)
- Proposition 6.2 (exact value at the source in one dimension)
- Theorem 6.3 (singularity and sign-change threshold $2s=d$)
- Theorem 6.4 (instantaneous loss of compact support of the fundamental solution; failure of finite propagation)

### Part III — m7 — Exact fractional obstacle solution and a sharp critical-order no-go theorem in one dimension

- Theorem 4.1 (exact free-boundary solution)
- Corollary 4.2 (scaling and quantitative boundary data)
- Proposition 4.3 (rigidity within the quadratic Sonine family)
- Theorem 5.1 (no decaying solution at or above $s=1/2$)
- Corollary 5.2 (sharp existence threshold)

### Part IV — m1 — Time-fractional Caputo spectral heat equation on an interval

- Theorem 1 (Exact spectral solution, positivity, and initial limit)
- Theorem 2 (Exact boundary derivative and boundary-layer profile)
- Theorem 3 (Sharp $L^p$ boundary-gradient threshold)
- Theorem 4 (Exact one-power smoothing and the $H^{3/2}$ threshold)
- Theorem 5 (Exact large-time algebraic asymptotics)
- Theorem 6 (Caputo versus Riemann--Liouville: exact identity and initial layer)
- Corollary 4.1 (Sharp $A$-power threshold for constant data)
- Corollary 4.2 (Sharp $H^{3/2}$ extension threshold for constant data)

### Part V — m6 — Space-fractional wave and Klein–Gordon equations: sharp propagation, tail and moment thresholds

- Theorem 1 (Exact solution, uniqueness and energy)
- Theorem 2 (Finite propagation at $s=1$)
- Theorem 3 (No finite propagation for every $0<s<1$)
- Theorem 4 (Fundamental solutions and their tails)
- Theorem 5 (Sharp absolute-moment threshold)
- Theorem 6 (Exact center of mass above $s=\tfrac12$)
- Theorem 7 (Closed form in Fresnel integrals)
- Corollary 7.1 (Direct tail check)
- Proposition 7.2 (Wave endpoint $s=1$, $d=1$)

### Part VI — m2 — Bessel-tempered fractional heat equations: exact subordination, sharp exponential tails, moments and spectral thresholds

- Theorem 2.3 (Positive Gaussian mixture, maximum principle and scaling)
- Theorem 4.2 (Sharp exponential tail for $\lambda>0$)
- Theorem 4.3 (Polynomial tail at $\lambda=0$)
- Corollary 4.4 (Exact consistency checks)
- Theorem 5.1 (Exact moments for $\lambda>0$)
- Theorem 5.2 (Sharp polynomial-moment transition at $\lambda=0$)
- Theorem 5.3 (Sharp exponential-moment radius and endpoint criterion)
- Theorem 6.1 (Bessel-kernel form)
- Corollary 6.2 (Limits and tail constant)
- Theorem 7.1 (Positivity, exact eigenmodes and spectral gap)

### Part VII — m4 — Sharp restricted fractional Hardy inequalities on half-spaces

- Proposition 3 (sign threshold \(\alpha=s\), non-uniqueness of harmonic powers, and counterexample)
- Theorem 4 (exact ground-state identity on a half-space)
- Theorem 5 (sharp restricted fractional Hardy inequality on half-spaces)
- Theorem 6 (sharpness: exact ratio for an explicit family)
- Corollary 7 (non-attainment on \(C_c^\infty\) and critical endpoint failure)
- Proposition 8 (whole-line even power action and exact gap)
- Proposition 9 (endpoint and \(s=\tfrac12\) values)

### Part VIII — m5 — Sharp modulational spectral threshold at $\alpha=1$ for plane waves of the defocusing space-fractional cubic Schrödinger equation

- Theorem 2.1 (Exact plane waves and conserved quantities)
- Proposition 2.2 (Closed-form Bogoliubov matrix, discriminant, and mode classification)
- Theorem 2.4 (Sharp $\alpha=1$ dichotomy on the torus $\mathbb T_{2\pi}$)
- Corollary 2.5 (Exact amplitude and exponent thresholds for carrier $|k|=1$)
- Theorem 2.6 (Sharp dichotomy on Euclidean space $\mathbb R^d$: no positive amplitude threshold in the concave regime)
- Proposition 2.7 (Explicit Jordan and exponential solutions; counterexamples)

## Notes

- Source reports were copied byte-identical into `results/census/sources_vol1/`; they are also in the companion project `p-46c6b8f0e0c343cdae67c8c4dd7fd61a/repo/.ultramath/`.
- The volume `.tex`/`.pdf` in the companion results is the authoritative compiled text; the *Findings at a glance* section is at the front.
- This book is one of nine compiled volume-I books absent from the census; the other seven are `fractional_differential_geometry_findings`, `fractional_general_relativity_findings`, `fractional_operator_spectral_theory_findings`, `fractional_quantum_mechanics_findings`, `friction_findings`, `open_problems_findings`, `relativistic_mechanics_findings` — no `swarm_*/report.md` directories exist under `results/` for them.
- The 26 `results/proofcheck/` packages (and `results/novelty_audit_26_theorems.md`) audited selected candidate theorems from the source reports; they did not enumerate the rest.
