# Corpus census — candidate-new theorems across the 434 companion reports

**Date:** 27 December 2026 · **Status:** final — all 12 batches screened, validated and accepted.  
**Question answered:** *run the same screen across the other ~470 reports and give me a full count of new theorems.*

## Answer

Across the **434 reports** of the companion project's 53 findings volumes (byte-identical copies in
`results/census/sources/`; one row each in `results/census/census_all.tsv`), the screen counts:

| measure | count |
|---|---:|
| reports | 434 |
| — screened here | 419 |
| — already proofchecked in the two funnels (excluded, label `audited-funnel`) | 15 |
| headline theorem-type items (`n_items`) | 1,688 |
| **candidate-new items (`n_new`)** | **1,237** |
| extensions / sharpened versions of known or archived results (`n_ext`) | 328 |
| classical / archived / restatements / audit (`n_cls`) | 120 |
| undecided (`n_unc`) | 3 |

So **1,237 candidate-new theorem-type items** — 73.3 % of the 1,688 headline
items, 3.0 per screened report.

`candidate-new` is a screening judgement made from the title, abstract / "Summary of results" and the
headline Theorem/Proposition/Corollary statements only: *not classical textbook material, not quoted
from the archive or another report, not a named known theorem*. **No proof was checked and no literature
search was run** for this count; it is not a priority claim. Counts are per report — overlapping claims
across different reports are not deduplicated.

**Screener spread.** Five batches were screened twice independently (185 reports). Switching all five to
their second screen raises the total to **1,341** (+8.4 %); an independent blind recount of a 25-report
B12 sample came out **14 % lower** than its first screen. Treat 1,237 as the point estimate of a band
of roughly **1,060–1,340** (see §5).

## 1. The twelve batches (primary screen per batch)

| batch | reports | screened | audited | primary screen (swarm/member, model) | n_items | n_new | n_ext | n_cls | n_unc |
|---|---:|---:|---:|---|---:|---:|---:|---:|---:|
| B01 | 30 | 30 | 0 | smy5flko2/m12 (mistral-5-flash) | 149 | 84 | 47 | 17 | 1 |
| B02 | 31 | 31 | 0 | smy5flko2/m9 (kimi-k3.1-pro) | 149 | 114 | 17 | 18 | 0 |
| B03 | 40 | 40 | 0 | smy5flko2/m6 (deepseek-v4.1-flash) | 177 | 137 | 29 | 11 | 0 |
| B04 | 40 | 39 | 1 | smy5flko2/m1 (deepseek-v4.1-flash) | 139 | 108 | 20 | 11 | 0 |
| B05 | 30 | 30 | 0 | smy5flko2/m4 (deepseek-v4.1-flash) | 140 | 109 | 18 | 13 | 0 |
| B06 | 32 | 27 | 5 | smy5flko2/m7 (kimi-k3.1-pro) | 94 | 54 | 25 | 15 | 0 |
| B07 | 40 | 40 | 0 | smy5flko2/m3 (deepseek-v4.1-flash) | 134 | 122 | 10 | 2 | 0 |
| B08 | 37 | 37 | 0 | smy5ft49z/m1 (deepseek-v4.1-flash) | 172 | 136 | 28 | 8 | 0 |
| B09 | 40 | 37 | 3 | smy5ft49z/m2 (deepseek-v4.1-flash) | 161 | 89 | 51 | 19 | 2 |
| B10 | 36 | 32 | 4 | smy5fuc6z/m2 (mistral-5-flash) | 120 | 67 | 52 | 1 | 0 |
| B11 | 39 | 39 | 0 | smy5fv0pg/m1 (deepseek-v4.1-flash) | 134 | 107 | 23 | 4 | 0 |
| B12 | 39 | 37 | 2 | smy5flko2/m5 (deepseek-v4.1-flash) | 119 | 110 | 8 | 1 | 0 |
| **total** | **434** | **419** | **15** | | **1,688** | **1,237** | **328** | **120** | **3** |

Each batch is one `census.tsv` of 30–40 rows. Every row was validated: exact 11-column header, one row
per manifest report, `n_items >= n_new+n_ext+n_cls+n_unc`, the `already_audited=Y` rows zeroed as
`audited-funnel`, allowed labels only, headline ≤ 150 chars without tabs. `results/census/batch_sources.tsv`
records the accepted path and totals per batch; `results/census/build_census.py` re-runs the validation
and merges the rows into `census_all.tsv`. Primary screens: 8 batches from swarm `smy5flko2`
(B01, B02, B03, B04, B05, B06, B07, B12), 2 from `smy5ft49z` (B08, B09), 1 from `smy5fuc6z` (B10), 1 from
`smy5fv0pg` (B11).

## 2. Report labels

| batch | strong-new | modest-new | extension-only | classical-audit | mixed | cannot-tell | audited-funnel |
|---|---:|---:|---:|---:|---:|---:|---:|
| B01 | 3 | 2 | 8 | 0 | 17 | 0 | 0 |
| B02 | 14 | 2 | 3 | 0 | 12 | 0 | 0 |
| B03 | 18 | 22 | 0 | 0 | 0 | 0 | 0 |
| B04 | 11 | 21 | 4 | 0 | 3 | 0 | 1 |
| B05 | 10 | 15 | 1 | 1 | 3 | 0 | 0 |
| B06 | 13 | 3 | 2 | 0 | 9 | 0 | 5 |
| B07 | 25 | 13 | 2 | 0 | 0 | 0 | 0 |
| B08 | 20 | 13 | 1 | 0 | 3 | 0 | 0 |
| B09 | 5 | 24 | 5 | 0 | 3 | 0 | 3 |
| B10 | 9 | 14 | 3 | 0 | 6 | 0 | 4 |
| B11 | 21 | 11 | 6 | 0 | 1 | 0 | 0 |
| B12 | 11 | 25 | 1 | 0 | 0 | 0 | 2 |
| **total** | **160** | **165** | **36** | **1** | **57** | **0** | **15** |

Labels are per report: `strong-new` / `modest-new` (claimed results are mostly or entirely candidate-new),
`extension-only` (only extensions of known/archived results), `mixed` (new and extension/classical items),
`classical-audit` (no new claim), `cannot-tell`, `audited-funnel` (excluded).
Of the 419 screened reports, 325 (78 %) are labelled
strong-new or modest-new, 57 mixed, 36 extension-only, 1 classical-audit.

## 3. Per-volume breakdown (53 volumes)

| volume | reports | n_items | n_new | n_ext | n_cls | n_unc |
|---|---:|---:|---:|---:|---:|---:|
| padic_kk_findings | 15 | 102 | 78 | 6 | 18 | 0 |
| adelic_kk_findings | 14 | 108 | 71 | 19 | 17 | 1 |
| fractional_qseries_modular_findings | 8 | 67 | 50 | 12 | 5 | 0 |
| riemann_hypothesis_findings_ii | 16 | 64 | 49 | 11 | 4 | 0 |
| fractional_differential_geometry_findings_iv | 16 | 58 | 47 | 10 | 1 | 0 |
| fractional_open_qft_iii_findings | 8 | 63 | 42 | 14 | 7 | 0 |
| fractional_algebraic_geometry_findings | 8 | 41 | 35 | 3 | 3 | 0 |
| fractional_qft_string_findings_iv | 8 | 37 | 35 | 2 | 0 | 0 |
| fractional_open_qft_findings | 8 | 38 | 33 | 4 | 1 | 0 |
| fractional_open_qft_ii_findings | 8 | 58 | 33 | 17 | 6 | 2 |
| fractional_pde_findings_ii | 8 | 32 | 31 | 1 | 0 | 0 |
| fractional_qft_string_findings_iii | 8 | 34 | 29 | 3 | 2 | 0 |
| fractional_qft_string_findings_vi | 8 | 31 | 28 | 3 | 0 | 0 |
| kk_fractional_findings | 8 | 30 | 28 | 2 | 0 | 0 |
| fractional_general_relativity_findings_v | 8 | 38 | 27 | 11 | 0 | 0 |
| fractional_general_relativity_findings_iv | 8 | 31 | 26 | 3 | 2 | 0 |
| fractional_qft_string_findings_v | 8 | 33 | 26 | 7 | 0 | 0 |
| riemann_hypothesis_findings_iv | 8 | 28 | 26 | 2 | 0 | 0 |
| fractional_krein_space_findings | 8 | 26 | 25 | 0 | 1 | 0 |
| fractional_qft_string_findings | 6 | 48 | 25 | 13 | 10 | 0 |
| fractional_qseries_modular_findings_ii | 7 | 26 | 25 | 0 | 1 | 0 |
| fractional_cosmology_findings_ii | 8 | 31 | 24 | 4 | 3 | 0 |
| fractional_differential_geometry_findings_iii | 8 | 23 | 23 | 0 | 0 | 0 |
| fractional_cosmology_findings | 8 | 21 | 21 | 0 | 0 | 0 |
| fractional_general_relativity_findings_iii | 8 | 36 | 21 | 10 | 5 | 0 |
| fractional_krein_space_findings_iii | 5 | 22 | 21 | 1 | 0 | 0 |
| fractional_qseries_modular_findings_iv | 8 | 23 | 21 | 2 | 0 | 0 |
| friction_findings_ii | 8 | 23 | 21 | 2 | 0 | 0 |
| fractional_pde_findings_vi | 8 | 22 | 20 | 1 | 1 | 0 |
| riemann_hypothesis_findings_iii | 8 | 25 | 20 | 1 | 4 | 0 |
| relativistic_mechanics_findings_ii | 8 | 26 | 19 | 7 | 0 | 0 |
| fractional_general_relativity_findings_ii | 8 | 22 | 18 | 3 | 1 | 0 |
| fractional_interacting_qft_findings | 7 | 33 | 17 | 12 | 4 | 0 |
| fractional_qseries_modular_findings_v | 8 | 21 | 17 | 4 | 0 | 0 |
| riemann_hypothesis_findings_v | 8 | 25 | 17 | 5 | 3 | 0 |
| relativistic_mechanics_findings_iii | 8 | 24 | 16 | 7 | 1 | 0 |
| fractional_krein_space_findings_ii | 8 | 16 | 14 | 2 | 0 | 0 |
| fractional_qseries_modular_findings_iii | 4 | 32 | 14 | 18 | 0 | 0 |
| fractional_quantum_mechanics_findings_ii | 8 | 25 | 14 | 11 | 0 | 0 |
| kk_open_questions_findings | 8 | 24 | 14 | 7 | 3 | 0 |
| fractional_quantum_mechanics_findings_iii | 8 | 27 | 13 | 11 | 3 | 0 |
| fractional_quantum_mechanics_findings_v | 8 | 16 | 13 | 3 | 0 | 0 |
| fractional_differential_geometry_findings_ii | 8 | 14 | 12 | 2 | 0 | 0 |
| fractional_pde_findings_iv | 8 | 15 | 12 | 3 | 0 | 0 |
| fractional_qft_string_findings_vii | 8 | 23 | 10 | 8 | 5 | 0 |
| fractional_pde_findings_iii | 7 | 17 | 9 | 8 | 0 | 0 |
| fractional_quantum_mechanics_findings_iv | 8 | 16 | 9 | 3 | 4 | 0 |
| friction_findings_iii | 8 | 16 | 8 | 6 | 2 | 0 |
| relativistic_mechanics_findings_iv | 8 | 15 | 8 | 7 | 0 | 0 |
| fractional_pde_findings_v | 8 | 19 | 7 | 12 | 0 | 0 |
| fractional_qseries_modular_findings_vi | 8 | 22 | 6 | 16 | 0 | 0 |
| fractional_pde_findings_vii | 8 | 15 | 5 | 9 | 1 | 0 |
| fractional_qft_string_findings_ii | 1 | 6 | 4 | 0 | 2 | 0 |
| **total** | **434** | **1,688** | **1,237** | **328** | **120** | **3** |

## 4. Largest candidate-new packages (top 25 reports by `n_new`)

This ranking is mechanical (by `n_new`) and favours reports with many headline items. Each member's
`report.md` under `.ultramath/<swarm>/<member>/` has its own top-5 list with one-line summaries.

| n_new / n_items | report (volume / swarm_dir) | label | headline |
|---:|---|---|---|
| 13 / 13 | padic_kk_findings/swarm_smxveokvc_m2 | strong-new | Finite-level zeta zeros lie on the critical line; exact heat/zeta laws and Newton slopes for p-adic circles. |
| 11 / 15 | fractional_qft_string_findings/swarm_smy45encj_m6 | strong-new | Reflection-graded N=2 fractional worldline: Witten index 1, index rigidity under odd deformations, finite-cycle SUSY, no fractional spin/statistics |
| 11 / 11 | fractional_open_qft_iii_findings/swarm_smy4re7kw_m1 | strong-new | Exact lattice/continuum strain Ward identities and nonlocal stress kernel for DGR fractional Phi^4_3; no local quadratic stress tensor for 0<s<1. |
| 10 / 11 | fractional_qseries_modular_findings/swarm_smy4v4gqj_m7 | strong-new | Fractional Laplacian on the circle: Jacobi theta kernels, fractional heat/Green kernels, fractional Lambert series, no-modular-weight obstruction. |
| 9 / 15 | adelic_kk_findings/swarm_smxvgo1ze_m7 | mixed | Massive and finite-level KK determinants exhibit explicit tensor, gluing and cutoff multiplicative anomalies. |
| 9 / 12 | fractional_qseries_modular_findings/swarm_smy4v4gqj_m6 | strong-new | Fractional Weyl calculus on Lambert and Eisenstein series: Mellin-Barnes asymptotics, modular reciprocities and root-of-unity boundary expansions. |
| 9 / 9 | fractional_differential_geometry_findings_iv/swarm_smy55f1fh_m3 | modest-new | Riemann–Liouville and Hadamard fractional parallel transport: singular endpoint obstruction and exact cocycle/gauge defects |
| 9 / 9 | fractional_general_relativity_findings_v/swarm_smy57rzgn_m7 | strong-new | Exact extended-source magnification transport identity and ball formula for the fractional point lens, with sharp order threshold s=1. |
| 8 / 10 | padic_kk_findings/swarm_smxvenfuf_m5 | mixed | Universal super-polynomial counting for positive additive adelic weights; spectral zeta and Mellin transform diverge everywhere. |
| 8 / 9 | adelic_kk_findings/swarm_smxvgo1ze_m4 | mixed | Exact p-adic heat/jump/Green kernels and compact adelic products with super-polynomial small-time heat traces. |
| 8 / 9 | fractional_open_qft_iii_findings/swarm_smy4re7kw_m4 | strong-new | Two-loop linearized self-energy for every even harmonic, exact anisotropic RG tower, kinetic-quartic mixing and positivity obstruction at s=1. |
| 8 / 8 | fractional_krein_space_findings_iii/swarm_smy5elw3c_m4 | strong-new | Inertia dichotomy for signed distributed-order fractional Fourier multipliers on the torus, with an explicit oscillating counterexample. |
| 7 / 11 | fractional_algebraic_geometry_findings/swarm_smy4yer44_m7 | mixed | Fractional-integral semigroup of plane curve branches, fractional-derivative no-go, mixed-order intersection multiplicity, and period resonances |
| 7 / 10 | fractional_qseries_modular_findings/swarm_smy4v4gqj_m3 | strong-new | Exact fractional Jackson/Al-Salam/Caputo calculus of q-Pochhammer products, partial theta, Lambert series and q-Mittag-Leffler functions. |
| 7 / 9 | fractional_open_qft_ii_findings/swarm_smy4pcj4c_m6 | strong-new | Ward-identity no-go for local stress tensors built from arbitrary Wick composites; exact nonlocal canonical tensor and fractional-Maxwell no-go |
| 7 / 8 | adelic_kk_findings/swarm_smxvgr9e1_m6 | mixed | Number-field KK and Dedekind values admit sharp p-adic defect valuations and no nonzero continuous corrective weight. |
| 7 / 8 | fractional_general_relativity_findings_iv/swarm_smy567602_m1 | strong-new | Isotropic alpha-stable Levy noise in fractional TT gravitational waves: sharp almost-sure energy threshold, tail index, non-causality. |
| 7 / 7 | adelic_kk_findings/swarm_smxvgo1ze_m6 | strong-new | Renormalized polynomial-dispersion KK products give exact zeta/L-value identities and sharp physical-half-plane obstructions. |
| 7 / 7 | fractional_qft_string_findings_iv/swarm_smy52f1ow_m2 | modest-new | Full local conformal anomaly and finite nonconstant-Weyl Polyakov formula for P_{1/2} on S^2, with general-order structural formula |
| 7 / 7 | fractional_qft_string_findings_v/swarm_smy53ro7n_m7 | strong-new | Exact CP² zeta determinants for A, P₂ and P₄, with multiplicative anomaly, Weyl scaling, and fractional determinants. |
| 7 / 7 | padic_kk_findings/swarm_smxvenfuf_m2 | strong-new | Compact p-adic circle: exact heat/zeta formulas, log-periodic Weyl law, and sharp interpolation obstruction. |
| 7 / 7 | padic_kk_findings/swarm_smxveokvc_m8 | strong-new | Weighted adelic Laplacian has explicit compact-resolvent criterion but its spectral zeta diverges for every s>0. |
| 6 / 15 | fractional_qft_string_findings/swarm_smy45encj_m2 | mixed | Second-quantized space-fractional KG/Dirac fields: spectrum condition and microcausality fail for every 0<s<1, with exact spacelike commutator tails |
| 6 / 11 | fractional_qseries_modular_findings/swarm_smy4v4gqj_m2 | modest-new | Fractional calculus on the upper half-plane: fractional Laplacians, fractional Maass shifts, and fractional Eichler period asymptotics. |
| 6 / 11 | padic_kk_findings/swarm_smxvenfuf_m7 | mixed | No canonical Q_p-valued Einstein-Hilbert action, alongside explicit p-adic Ricci-flat/KK solutions and PDE dichotomies. |

## 5. Reliability: duplicate screens, blind recount, what the spread means

### 5.1 Five batches were screened twice, independently

| batch | reports | primary | n_new | second screen | n_new | identical rows | same n_new rows | primary n_new+n_ext | second n_new+n_ext |
|---|---:|---|---:|---|---:|---:|---:|---:|---:|
| B01 | 30 | smy5flko2/m12 (mistral-5-flash) | 84 | smy5flko2/m2 (deepseek-v4.1-flash) | 110 | 5/30 | 7/30 | 131 | 131 |
| B04 | 40 | smy5flko2/m1 (deepseek-v4.1-flash) | 108 | smy5flko2/m8 (kimi-k3.1-pro) | 109 | 8/40 | 14/40 | 128 | 143 |
| B09 | 40 | smy5ft49z/m2 (deepseek-v4.1-flash) | 89 | smy5ft49z/m3 (kimi-k3.1-pro) | 89 | 5/40 | 13/40 | 140 | 120 |
| B10 | 36 | smy5fuc6z/m2 (mistral-5-flash) | 67 | smy5fuc6z/m1 (deepseek-v4.1-flash) | 107 | 9/36 | 10/36 | 119 | 119 |
| B11 | 39 | smy5fv0pg/m1 (deepseek-v4.1-flash) | 107 | smy5fuc6z/m1 (deepseek-v4.1-flash) | 144 | 14/39 | 16/39 | 130 | 153 |
| **5-batch total** | **185** | | **455** | | **559** | | | **648** | **666** |

*Notes.* Rows = 30/40/40/36/39 for B01/B04/B09/B10/B11. `identical rows` = rows where the full tuple
(`n_items`, `n_new`, `n_ext`, `n_cls`, `n_unc`, `label`) agrees; `same n_new rows` = rows with the same
`n_new`. Second-screen TSVs (under `.ultramath/`, gitignored, not committed): B01 `.ultramath/smy5flko2/m2/census.tsv`;
B04 `.ultramath/smy5flko2/m8/census.tsv`; B09 `.ultramath/smy5ft49z/m3/census.tsv`; B10 `.ultramath/smy5fuc6z/m1/census.tsv`;
B11 `.ultramath/smy5fuc6z/m1/census_B11.tsv`. The same paths are in `results/census/build_census.py`.

What the pairs show:

- **Row-level agreement is low** (5–14 of 30–40 rows identical); the disagreements are not random noise but
  mostly one convention choice: whether a result that settles an archived open point by widening or
  sharpening an archived statement is `n_new` (the report's own framing) or `n_ext`. The strict screen
  calls it `n_ext`; the loose screen calls it `n_new`.
- Consequently `n_new` alone moves a lot between screeners (B01 84→110, B10 67→107, B11 107→144),
  while the number of **claimed non-classical results** (`n_new + n_ext`) is much more stable:
  across the five pairs it is 648 (primary) vs 666 (second screens), +2.8 %,
  and exactly equal on B01 (131 = 131) and B10 (119 = 119). The B04 pair agrees on `n_new` within 1
  (108 vs 109) and the B09 pair exactly (89 vs 89).
- The primary B04 screener itself notes that roughly 20 items would move from `n_ext` to `n_new` under
  the open-point-closure convention (`m1/report.md`, via m11's `qualitative_notes.md`).

### 5.2 Blind calibration recount (B12 sample)

`smy5flko2/m10` drew a seeded random sample of 25 of the 39 B12 rows (seed 20261227) and recomputed them
blind. Original sample totals `(n_items, n_new, n_ext, n_cls, n_unc) = (77, 71, 5, 1, 0)`; recount
`(73, 61, 7, 3, 2)`. 18/25 rows identical; 7 differ (body-only corollaries, Examples/Scope counted as
items, archived propositions called classical, mixed blocks made `n_unc`). `n_new` −14 %. The member did
not extrapolate; the sample is one batch. The 25-row calibration `census.tsv` is a sample only and is
**not** included in `census_all.tsv` or in any total here.

### 5.3 The band quoted in the answer

- **Point estimate 1,237** — first accepted screen per batch (the primary in §1).
- **1,341** — the same corpus with all five duplicated batches replaced by their second screen.
- **≈1,060** — the point estimate scaled by the −14 % blind-recount gap (indicative only).

## 6. Excluded from the count: the 15 funnel-audited reports

These 15 reports went through the two proofcheck funnels (`results/funnel/`, `results/funnel2/`) and
are recorded in the census as `audited-funnel` with all counts 0. Their verdicts (not re-derived here):

| batch | report | package | funnel verdict |
|---|---|---|---|
| B04 | fractional_differential_geometry_findings_iv/swarm_smy53zv3c_m1 | S2RES | funnel 1: VERIFIED WITH CORRECTION — $R_s$ metric iff $1<s\le3/2$; Lemma A/B, concavity, metric range survive; integral representation prior |
| B06 | fractional_krein_space_findings_ii/swarm_smy5apaiy_m1 | OVERLAP_KREIN1 | funnel 2: shared upper-lip KL core verified (prior); localized GAP OR FALSE clause; complementary extension |
| B06 | fractional_krein_space_findings_ii/swarm_smy5apaiy_m3 | KREIN3 | funnel 2: VERIFIED WITH CORRECTION — inertia, determinant, integer-endpoint and threshold theorems correct (prose/verifier corrections) |
| B06 | fractional_krein_space_findings_ii/swarm_smy5apaiy_m8 | KREIN8 | funnel 2: Theorems 1–3 VERIFIED WITH CORRECTION; uniform $O(d)$ bounds survive; verifier weak; one ancillary claim false |
| B06 | fractional_quantum_mechanics_findings_iv/swarm_smy56e487_m2 | RENYI (4d) | funnel 1: VERIFIED WITH CORRECTION — exact thresholds survive; qualitative threshold prior |
| B06 | fractional_quantum_mechanics_findings_iv/swarm_smy56e487_m4 | LOEWNER (iv) | funnel 1: VERIFIED WITH CORRECTION — main theorems hold; classical ingredients prior; fixed-state classification / unbounded theorem survive(uncertain) |
| B09 | fractional_quantum_mechanics_findings_iii/swarm_smy54xc8w_m2 | MONOTONE | funnel 1: VERIFIED — but PRIOR (classical: Ando–Hiai, Hiai–Sano, Kraus, Löwner) |
| B09 | fractional_quantum_mechanics_findings_iii/swarm_smy54xc8w_m3 | RENYI (3d) | funnel 1: VERIFIED WITH CORRECTION — exact thresholds survive; qualitative threshold prior |
| B09 | kk_open_questions_findings/swarm_smy5auys4_m1 | KK1 | funnel 2: VERIFIED WITH CORRECTION — explicit family survives (bolt condition squared); framework/quotes prior |
| B10 | relativistic_mechanics_findings_iv/swarm_smy5akore_m2 | RELMECH2 | funnel 2: **GAP OR FALSE** — Cor. 3.2 / bound (3.14) false; core Theorem 3.1, Thm 4.1, Cor. 4.2–4.3 verified with correction |
| B10 | relativistic_mechanics_findings_iv/swarm_smy5akore_m8 | OVERLAP_RELMECH8 | funnel 2: shared upper-lip KL core verified (prior); prescription support gap; complementary extension |
| B10 | fractional_pde_findings_vii/swarm_smy59stgp_m1 | FUJITA | funnel 1: **GAP OR FALSE** — Theorem A quantitative bound (0.3)/(0.5) false; Lemmas 1–2, Theorem B and Cor. C(ii) stand |
| B10 | fractional_quantum_mechanics_findings_ii/swarm_smy530777_m7 | RENYI (2d) | funnel 1: VERIFIED WITH CORRECTION — exact thresholds survive; qualitative threshold prior |
| B12 | fractional_quantum_mechanics_findings_v/swarm_smy57rz97_m5 | RENYI (5d) | funnel 1: VERIFIED WITH CORRECTION — exact thresholds survive; qualitative threshold prior |
| B12 | fractional_quantum_mechanics_findings_v/swarm_smy57rz97_m6 | LOEWNER (v) | funnel 1: VERIFIED WITH CORRECTION — main theorems hold; one false displayed finite-t inequality (repairable) |

Source: `results/funnel/VERDICT.md` (5 packages, swarm `smy5blei1`) and `results/funnel2/VERDICT.md`
(4 packages + KREIN1/RELMECH8 overlap, swarm `smy5dy34b`).

## 7. Separate tallies from the earlier rounds (not included in the 1,237)

- **26-theorem literature audit** (`results/novelty_audit_26_theorems.md`, revised 27 Dec): 26 candidate
  theorem packages → 17 NEW SHARPENING/EXTENSION, 6 NEW EXPLICIT CONSTANT/COUNTEREXAMPLE, 3 KNOWN/CLASSICAL
  (the three weak rows OP-2, GR-2, GR-3 were re-searched; see the file for the revised wording).
- **Funnel 1** (5 packages, 9 reports): RENYI, LOEWNER, S2RES survive with local corrections; MONOTONE
  verified but entirely prior; FUJITA Theorem A false (Theorem B stands).
- **Funnel 2** (4 packages + overlap, 6 reports): KK1, KREIN3, KREIN8, RELMECH2 survive with corrections
  (RELMECH2 Cor. 3.2 false); KREIN1/RELMECH8 share a classical core.

These are package-level proofcheck + literature verdicts in different units from the screening census;
they are not added into 1,237.

## 8. Caveats

1. **Screening only.** Every number is a text-screen count of headline items; nothing here was
   proofchecked or searched against the literature. "Candidate-new" ≠ new theorem in the strict sense.
   The funnel/audit verdicts in §6–7 show what happens when packages are actually checked (one Theorem A
   false, one Cor. 3.2 false, several repairs).
2. **Counts are per report.** Overlaps between reports (e.g. B10 vs B11 on the fractional QFT
   determinants; several p-adic KK reports) are counted once per report, so the total is not a count of
   distinct theorems.
3. **New-vs-extension and item granularity are judgement calls** (see §5). Point estimate 1,237;
   duplicate-screen maximum 1,341; blind-recount-scaled ≈1,060.
4. **The audited 15 are excluded** (zero counts); the 26-package audit and funnels are separate.
5. **Conditional claims are counted as stated** (e.g. RH-conditional results, explicit hypotheses);
   the notes column quotes each report's own attribution (archived / classical / new).
6. Three items are `n_unc`: B01 `adelic_kk_findings/swarm_smxvgo1ze_m1` (Theorem C status only
   parenthetical), B09 `fractional_open_qft_ii_findings/swarm_smy4pcj4c_m3` (Prop 4.2 conditional) and
   `.../swarm_smy4pcj4c_m6` (Prop 6.2 conditional).
7. One report is `classical-audit` with no new claim: B05 `fractional_qft_string_findings/swarm_smy45encj_m8`.
8. One accepted primary row carries a label/count mismatch: B09 `fractional_general_relativity_findings_iii/swarm_smy55p1ko_m5` is labelled `extension-only` although 1 of its 5 items is `n_new` (n_items 5, n_new 1, n_ext 3, n_cls 1). It is reproduced as accepted; the reconciliation (m11) flagged it as a warning and relabelling it `mixed` would not change any count.

## 9. Files

- `results/census/CENSUS.md` — this report.
- `results/census/census_all.tsv` — 434 rows, one per report (schema in `README.md`), the primary screen per batch.
- `results/census/batch_sources.tsv` — per-batch provenance: reports, screened, audited, swarm, member, model, totals, path.
- `results/census/manifest.tsv`, `batches/B01..B12.txt`, `sources/` — the 434 byte-identical source reports (12.6 MB, 53 volumes; 431 `.md`, 3 `.tex`).
- `results/census/CENSUS_LIST.pdf` — 31-page landscape listing of all 434 reports by batch (counts, label, headline; source `CENSUS_LIST.tex`, generated by `make_census_list_pdf.py`).
- `results/census/B08_CANDIDATE_NEW_ITEMS.pdf` — 20-page item-level listing of the 136 candidate-new items of batch B08 (label, title, 1-3 sentence statement per item, grouped by report) plus an appendix of the other 36 B08 items (28 extensions, 8 classical); source `B08_items.tsv` (172 rows, one per headline item), index `B08_index.tsv`, generated by `make_b08_items_pdf.py` from the slices merged by `build_b08_items.py`.
- `results/census/B01_items.tsv` ... `B12_items.tsv` — item-level lists for all 12 batches: 1,688 rows, one per headline Theorem/Proposition/Corollary item (idx, volume, swarm_dir, item_label, kind, title, statement, class), validated per report against the census rows; merged by `build_batch_items.py` from the accepted 5-7-report slices of the eleven batch swarms.
- `results/census/Bxx_CANDIDATE_NEW_ITEMS.pdf` (12 files, 14-21 pages each) — the item-level listing of each batch's candidate-new items by report (label, title, 1-3 sentence statement) with an appendix of its other items; LaTeX source `Bxx_CANDIDATE_NEW_ITEMS.tex`, generated by `make_batch_items_pdf.py`.
- `results/census/ALL_CANDIDATE_NEW_ITEMS.pdf` — 186-page combined item-level list of all 12 batches: totals, the 40-report proofcheck shortlist, the 434-report index, all 1,237 candidate-new items by batch and report, and the appendix of the other 451 items (source `ALL_CANDIDATE_NEW_ITEMS.tex`, generated by `make_all_items_pdf.py`).
- `results/census/STRONG_CANDIDATES.md` + `strong_candidates.tsv` — the flagged shortlist for proofchecking (tiers of 12 / 18 / 10 reports, with reasons and key items), generated by `make_strong_candidates.py`.
- `results/census/README.md` — the screening protocol.
- `results/census/build_census.py` — validation + merge (run from the repo root).
- Member screens and their `report.md` (top-5 lists, anomalies) live under `.ultramath/<swarm>/<member>/` (gitignored, not committed).

