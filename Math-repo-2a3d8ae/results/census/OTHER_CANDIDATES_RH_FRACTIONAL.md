# Fractional calculus and the Riemann hypothesis — the uncensused volume I (`riemann_hypothesis_findings`) — 8 accepted reports, 85 theorem-type statements (27 Dec 2026)

The corpus census (`results/census/`, 434 `swarm_*/report.md` reports under `results/*/`) **does not cover**
the compiled volume I `results/riemann_hypothesis_findings.tex`
— *Fractional Calculus and the Riemann Hypothesis: Verified Findings* — whose eight accepted reports of swarm `smy3fiw8o` live only in the companion
`.ultramath/smy3fiw8o/m1..m8/report.md` (read-only copies in `results/census/sources_vol1/smy3fiw8o/`).
The census volumes of this programme start at `_ii`. This book is therefore an uncensused pool of candidate theorems.

The same programme's censused volumes `riemann_hypothesis_findings_ii`–`_v` hold another 40 reports, 142 items, 112 candidate-new (none yet priority-audited; `B03-04` is on the tier-3 shortlist of `STRONG_CANDIDATES.md`).

## Parts

| part | member | title | theorem-type statements | proofcheck package |
|---|---|---|---:|---|
| I | m1 | Fractional Calculus and Li-type Criteria for the Riemann $\xi$-Function | 13 | RH-1 |
| II | m4 | Fractional Riemann–Liouville calculus of theta kernels, exact Mellin representations of zeta, and sharp zero-location obstructions | 7 | RH-2 |
| III | m2 | Fractional moments of the Riemann zeta function and of its zero set: sharp abscissae, Marchaud–Mellin identities, and radial-moment blindness | 16 | none |
| IV | m7 | Fractional Sobolev and Riesz–Laplacian singularity thresholds for $\log|\zeta|$ and zero abscissae | 9 | RH-3 |
| V | m3 | Fractional Sobolev thresholds and positivity obstructions in the Riemann–Weil explicit formula | 9 | RH-3 |
| VI | m8 | Fractional Riesz means of prime-counting summatory functions: exact zero sums, sharp thresholds, and no-go results | 11 | RH-4 |
| VII | m5 | Fractional heat flows, the completed xi-function, and obstructions to real-zero preservation | 11 | none |
| VIII | m6 | Fractional calculus in the Hardy–Beurling–Nyman space: sharp Hadamard–Sobolev thresholds, fractional-difference smoothing, and no-go results for RH | 9 | none |
| **total** | | | **85** | |

`none` = no `results/proofcheck/` package exists for this report; the reports are accepted in the companion
swarm (8/8 directions solved) but have **not** been screened individually in this project.

## Headline verified results (from the volume's *Findings at a glance*)

- **Part I (m1)** — Real-order Li function $\lambda(\alpha)=\sum_\rho(1-x_\rho^\alpha)$: exact fractional resolvent representation; RH is equivalent to $\lambda(\alpha)\ge0$ for all $\alpha>0$; an explicit off-critical quartet has positive $\lambda(\alpha)$ for every $0<\alpha\le N-1$ yet $\lambda(N)<0$; complete monotonicity of $t\mapsto\Lambda(e^{-t})$ is equivalent to RH.
- **Part II (m4)** — Fractional integration of the alternating theta kernel gives $\eta(s)$ times an explicit gamma ratio in the maximal strip $0<\Re s<2$, leaving critical-strip zeros unchanged; fractional Riemann–Liouville differentiation introduces a forced real zero $s_0=2(1-\{\alpha\})\in(0,2)$ for noninteger $\alpha=m+\{\alpha\}$, in the open critical strip only when $\{\alpha\}>1/2$.
- **Part III (m2)** — Radial zero moments converge exactly for $\alpha>1$, with double-pole asymptotics governed by Riemann–von Mangoldt; heat-trace identities by Mellin transform; an explicit critical-line quartet and an off-line quartet have identical radial moments of every order (radial moments are blind to RH); the full complex moment function determines an admissible zero multiset; fractional Besicovitch moments of $\zeta$ have an $\alpha$-independent abscissa.
- **Part IV (m7)** — $\log|x|\in W^{\alpha,p}$ precisely when $\alpha p<n$, with logarithmic failure at equality; the whole-line Riesz derivative satisfies $D_R^\beta\log|t|=-\Gamma(\beta)\cos(\pi\beta/2)|t|^{-\beta}$; RH is equivalent to local $W^{\alpha,p}$-regularity of $\log|\zeta|$ on every vertical line $1/2<\sigma<1$ and on the open strip $1/2<\Re s<1$; the critical line necessarily has singularities under RH.
- **Part V (m3)** — The separated Weil identity extends continuously to compactly supported tests exactly for $H^s$ with $s>1/2$, or to exponential tests of width $a>1/2$; both thresholds are sharp, with an explicit $H^{1/2}$ logarithmic counterexample and sharp exponential family; no unweighted global Sobolev space controls the prime functional.
- **Part VI (m8)** — For $\alpha>0$ the fractional Riesz mean of $\psi$ has an exact absolutely convergent zero expansion with coefficients $\Gamma(\alpha+1)\Gamma(\rho)/\Gamma(\rho+\alpha+1)$; the error abscissa is the supremum of zero real parts; fixed $\alpha>0$ never moves it; variable order $\alpha(x)\ge\sqrt x$ makes the $O(\sqrt x)$ criterion automatic; negative orders have slowly decaying coefficients.
- **Part VII (m5)** — The completed $\xi$-function has an exact theta–Fourier representation; the de Bruijn flow gives exact RH criteria at classical order; fractional powers of the generator require the forward smoothing flow in the Balakrishnan integral, and the positive de Bruijn direction diverges; stable fractional heat kernels $0<s<1$ map the zero-free Gaussian to an entire function with non-real zeros; the Caputo symbol $E_\beta(-t^\beta z^2)$ has order $2/\beta$.
- **Part VIII (m6)** — Generators $h_k$ belong to the shifted Hadamard–Sobolev space exactly for $\alpha<1/2$, with exact logarithmic divergence at $\alpha=1/2$; every nonzero finite combination has a logarithmic boundary singularity; orthogonal obstructions satisfy $N^\perp\cap H^{2,\alpha}=\{0\}$ for $\alpha>1/2$, so fractional integrals $\mathcal J^\alpha N$ are dense unconditionally above $1/2$; fractional difference spaces $L^\beta N$ are dense unconditionally for $\beta>1/2$.

## Suggested starting points (my judgement; not a ranked wave list)

Most distinctive unproofchecked statements, by part (verify against `results/proofcheck/` before re-auditing):

- **III / m2** — Theorem 2.1 (sharp abscissa for zero moments) and Theorem 2.4 (Mellin–heat-trace identity and small-time heat trace).
- **III / m2** — Theorem 4.1 and Corollary 4.2 (radial-moment blindness: an explicit critical-line quartet and off-line quartet with identical radial moments of every order).
- **III / m2** — Theorem 4.5 (complex fractional moments determine an admissible zero multiset) and Proposition 3.7 (no-go for zero-free/RH certification from $|D_t|^\alpha$-moments).
- **VII / m5** — Theorem 2.1 and Theorem 2.2 (exact fractional representations; Balakrishnan representation and divergence in the de Bruijn direction).
- **VII / m5** — Theorem 3.2 (non-real zeros for $0<s<1$) and Proposition 3.5 (sharp Pólya-frequency threshold among fractional heat kernels).
- **VII / m5** — Theorem 4.1 (sharp Caputo order threshold for universal hyperbolicity preservation) and Corollary 5.1 (one-way exact criteria).
- **VIII / m6** — Theorem 3.2 and Theorem 3.4 (sharp threshold for every nonzero finite combination) with Corollary 3.5.
- **VIII / m6** — Theorem 4.2, Theorem 4.3 (Hadamard fractional criteria), Theorem 5.2 (fractional difference criterion), Theorem 6.1 (finite-data obstruction).
- **I/II/IV/V/VI / m1/m4/m7/m3/m8** — proofcheck packages RH-1..RH-4 verified the reported candidate packages; the remaining theorem-type statements in these reports have not been individually audited.
- **IV / m7** — Theorem 5 (vertical-line fractional Sobolev criterion) and Theorem 6 (two-dimensional strip criterion).
- **V / m3** — Theorem 2.3 (compact-support extension and sharp Sobolev threshold), Theorem 2.4 (exponential tail threshold), Theorem 2.5 (global no-go).
- **VI / m8** — Theorem 5.2 (exact fractional Riesz–Perron zero expansion), Theorem 6.1 (exact abscissa formula), Theorem 8.1 and Theorem 8.2 (variable-order threshold and countermodel).

## Theorem-type statement inventory (automated heading scan)

Extracted from the report headings (`### Theorem …` and bold `**Theorem …**` paragraphs; lemmas, remarks, definitions and proofs omitted).
This is a screening-level inventory, not a priority verdict; a title containing `classical` is flagged as serving a classical input/identity.

### Part I — m1 — Fractional Calculus and Li-type Criteria for the Riemann $\xi$-Function

- Proposition 2.2 (Exact generating identity and zero-sum formula)
- Proposition 2.3 (Radius and critical line)
- Theorem 2.4 (Keiper–Li criterion)
- Proposition 2.5 (First Li coefficient)
- Theorem 3.2 (Fractional resolvent representation, \(0<\alpha<1\))
- Corollary 3.3 (RH and positive real orders)
- Theorem 4.1 (A quartet invisible to every order in a bounded range)
- Corollary 4.2 (Finite fractional-order tests cannot imply RH)
- Corollary 4.3 (No finite initial Li test)
- Theorem 5.1 (One-sided sign preservation under RH and its RL threshold)
- Theorem 6.2 (Complete monotonicity criterion for RH)
- Proposition 7.1 (Binomial moment identities)
- Corollary 7.2 (Finite reciprocal moments can be changed arbitrarily little by an off-critical quartet)

### Part II — m4 — Fractional Riemann–Liouville calculus of theta kernels, exact Mellin representations of zeta, and sharp zero-location obstructions

- Theorem 3.2 (exact fractional-integral representation of $\eta$ and $\zeta$)
- Corollary 3.3 (zero-location invariance under fractional integration)
- Corollary 3.4 (exact gamma-ratio twist of the completed $\xi$-function and broken modular symmetry)
- Corollary 3.5 (residues and boundary limits)
- Theorem 4.1 (Mellin transform of $D_{0+}^{\alpha}\varphi$)
- Corollary 4.2 (zeros and the forced-zero threshold)
- Proposition 4.4 (Caputo Mellin identity)

### Part III — m2 — Fractional moments of the Riemann zeta function and of its zero set: sharp abscissae, Marchaud–Mellin identities, and radial-moment blindness

- Theorem 2.1 (sharp abscissa for zero moments)
- Corollary 2.2 (second-order pole at the abscissa)
- Theorem 2.4 (Mellin–heat-trace identity and small-time heat trace)
- Theorem 2.6 (exact tail formula and size)
- Proposition 2.7
- Theorem 3.2 (fractional Sobolev/Besicovitch moments: exact identity and \(\alpha\)-independent abscissa)
- Corollary 3.3 (fractional order does not shift the abscissa)
- Theorem 3.5 (Marchaud formula for fractional Sobolev moments)
- Proposition 3.7 (no-go for zero-free/RH certification from \(|D_t|^\alpha\)-moments)
- Proposition 3.8
- Theorem 4.1 (radial-moment blindness; finite quartet)
- Corollary 4.2 (infinite radial blindness with zero counting)
- Theorem 4.5 (complex fractional moments determine an admissible zero multiset)
- Corollary 4.6 (logical status of RH in moment language)
- Proposition 4.8 (finite polynomial models with identical radial moments)
- Corollary 4.9 (finite zero data plus zero-counting law cannot certify RH)

### Part IV — m7 — Fractional Sobolev and Riesz–Laplacian singularity thresholds for $\log|\zeta|$ and zero abscissae

- Corollary 2 (local model at a zero)
- Proposition 3 (exact fractional Laplacian of \(\log|t|\))
- Corollary 4 (local \(L^p\) threshold for the Riesz derivative)
- Theorem 5 (vertical-line fractional Sobolev criterion)
- Theorem 6 (two-dimensional strip criterion)
- Corollary 7 (Riesz fractional derivative detects exactly the zero lines)
- Proposition 8 (critical-line obstruction under RH)
- Proposition 9 (quantitative blow-up near a zero)
- Corollary 10 (blow-up at an off-critical zero)

### Part V — m3 — Fractional Sobolev thresholds and positivity obstructions in the Riemann–Weil explicit formula

- Theorem 1.1 (Riemann–Weil explicit formula; classical)
- Theorem 2.3 (compact-support extension and sharp Sobolev threshold)
- Theorem 2.4 (exponential tail threshold and equality case)
- Theorem 2.5 (global no-go)
- Proposition 3.1 (fractional integration by parts)
- Corollary 3.2 (no fractional rescue of the critical and subcritical prime term)
- Theorem 4.1 (classical Weil positivity criterion)
- Corollary 4.2 (fractional Sobolev versions and their limits)
- Proposition 4.3 (why real nonnegativity alone cannot be continued to complex zeros)

### Part VI — m8 — Fractional Riesz means of prime-counting summatory functions: exact zero sums, sharp thresholds, and no-go results

- Proposition 3.1 (Riemann–Liouville representation)
- Theorem 5.2 (Exact fractional Riesz–Perron zero expansion)
- Theorem 6.1 (Exact abscissa formula)
- Corollary 6.2 (Exponent bounds weaker than RH)
- Corollary 6.3 (The \(\alpha=0\) and small-\(\alpha\) bridge)
- Theorem 7.1 (Mertens fractional mean)
- Proposition 7.3 (Riemann prime-counting mean and branch-point obstruction)
- Theorem 8.1 (Variable order at the \(\sqrt{x}\) threshold is vacuous)
- Theorem 8.2 (Finite-mode countermodel for variable order)
- Theorem 8.4 (Negative orders and fractional differentiation)
- Corollary 8.5 (Positivity alone is uninformative)

### Part VII — m5 — Fractional heat flows, the completed xi-function, and obstructions to real-zero preservation

- Proposition 1.1 (classical theta--Fourier representation)
- Proposition 1.2 (classical real-zero equivalence for the de Bruijn flow)
- Theorem 2.1 (exact fractional representations)
- Theorem 2.2 (exact Balakrishnan representation and divergence in the de Bruijn direction)
- Proposition 2.4 (complete monotonicity of the forward boundary values)
- Theorem 3.2 (non-real zeros for `0<s<1`)
- Proposition 3.4 (integer orders `s=m≥2`)
- Proposition 3.5 (sharp Pólya-frequency threshold among fractional heat kernels)
- Theorem 4.1 (sharp Caputo order threshold for universal hyperbolicity preservation)
- Corollary 5.1 (one-way exact criteria)
- Proposition 5.2

### Part VIII — m6 — Fractional calculus in the Hardy–Beurling–Nyman space: sharp Hadamard–Sobolev thresholds, fractional-difference smoothing, and no-go results for RH

- Proposition 2.1
- Theorem 3.2
- Theorem 3.4 (Sharp threshold for every nonzero finite combination)
- Corollary 3.5
- Theorem 4.2
- Theorem 4.3 (Hadamard fractional criteria)
- Theorem 5.2 (Fractional difference criterion)
- Corollary 5.4 (Persistence of the Sobolev singularity under \(L^\beta\))
- Theorem 6.1 (Finite-data obstruction)

## Notes

- Source reports were copied byte-identical into `results/census/sources_vol1/`; they are also in the companion project `p-46c6b8f0e0c343cdae67c8c4dd7fd61a/repo/.ultramath/`.
- The volume `.tex`/`.pdf` in the companion results is the authoritative compiled text; the *Findings at a glance* section is at the front.
- This book is one of nine compiled volume-I books absent from the census; the other seven are `fractional_differential_geometry_findings`, `fractional_general_relativity_findings`, `fractional_operator_spectral_theory_findings`, `fractional_quantum_mechanics_findings`, `friction_findings`, `open_problems_findings`, `relativistic_mechanics_findings` — no `swarm_*/report.md` directories exist under `results/` for them.
- The 26 `results/proofcheck/` packages (and `results/novelty_audit_26_theorems.md`) audited selected candidate theorems from the source reports; they did not enumerate the rest.
