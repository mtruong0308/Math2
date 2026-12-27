# PROOFCHECK WAVE 17B — second independent checker on the four remaining wave-17 targets (27 Dec 2026)

Scope: the four NOT FOUND items still under proofcheck by member m8 of wave 17 (`smy6br5yk`):
positions 8, 16, 24 and 32 of `results/census/PROOFCHECK_WAVE17_TARGETS.md`.
This wave is a **second, independent check** of the same four targets, run in parallel. Work only from the source
reports (and `results/census/NOT_FOUND_ITEMS.pdf`); do **not** read `.ultramath/smy6br5yk/m8/` or its in-progress
report/verdicts files — independence matters.

## Assignment (two independent checkers per target, different methods)

| member | pos | tier | target | registered direction / method |
|---|---:|---|---|---|
| m1 | 8 | A | FR-VI-T3.1 | Direct line-by-line proof audit of FR-VI-T3.1 (Caputo aging-law spectral boundary theorem): reconstruct every step and constant from the definitions |
| m2 | 8 | A | FR-VI-T3.1 | Falsification-first audit of FR-VI-T3.1: probe boundary cases and independently recompute the spectral quantities in sympy/mpmath |
| m3 | 16 | B | B08-37-Theorem1 | Direct line-by-line proof audit of B08-37-Theorem1 (2x2 Pick-kernel index classification): reconstruct every step from the definitions |
| m4 | 16 | B | B08-37-Theorem1 | Falsification-first audit of B08-37-Theorem1: brute-force matrix-inertia/index checks and counterexample probes in sympy |
| m5 | 24 | B | B05-30-Theorem | Direct line-by-line proof audit of B05-30-Theorem (positivity of the fractional de Sitter saddle): reconstruct every step from the definitions |
| m6 | 24 | B | B05-30-Theorem | Falsification-first audit of B05-30-Theorem: independent numerical/symbolic evaluation of the saddle and boundary cases |
| m7 | 32 | C | B01-16-Theorem4.1 | Direct line-by-line proof audit of B01-16-Theorem4.1 (no scalar quantum-modular completion at low fractional orders): reconstruct every step |
| m8 | 32 | C | B01-16-Theorem4.1 | Falsification-first audit of B01-16-Theorem4.1: attempt explicit counterexamples and independently test the obstruction |

## Targets (worklist order)

| pos | tier | ID | wave / rank | source report | statement lines | proof lines |
|---:|---|---|---|---|---|---|
| 8 | A | FR-VI-T3.1 | wave 13, rank 5 | `results/census/sources_vol1/smy3a7b4s/m6/report.md` | 290--341 | 342--689 |
| 16 | B | B08-37-Theorem1 | wave 9, rank 32 | `results/census/sources/fractional_krein_space_findings_iii/swarm_smy5elw3c_m7/report.md` | 73--103 | 379--542 |
| 24 | B | B05-30-Theorem | wave 14, rank 24 | `results/census/sources/fractional_cosmology_findings/swarm_smy57uud3_m8/report.md` | 40--58 | 108--385 |
| 32 | C | B01-16-Theorem4.1 | wave 16, rank 72 | `results/census/sources/fractional_qseries_modular_findings_vi/swarm_smy5a3jpa_m2/report.md` | 281--294 | 295--411 |

## Target details

### 8. FR-VI-T3.1 — tier A — wave 13, rank 5

**Exact spectral boundary theorem for the Caputo aging law**

- Source report: `results/census/sources_vol1/smy3a7b4s/m6/report.md`
- Statement lines: 290--341; proof lines: 342--689
- Full statement and proof are also reproduced in `results/census/NOT_FOUND_ITEMS.pdf` (search for the item ID).

### 16. B08-37-Theorem1 — tier B — wave 9, rank 32

**Complete index classification for the 2x2 Pick kernel**

- Source report: `results/census/sources/fractional_krein_space_findings_iii/swarm_smy5elw3c_m7/report.md`
- Statement lines: 73--103; proof lines: 379--542
- Full statement and proof are also reproduced in `results/census/NOT_FOUND_ITEMS.pdf` (search for the item ID).

### 24. B05-30-Theorem — tier B — wave 14, rank 24

**Positivity of the fractional de Sitter saddle**

- Source report: `results/census/sources/fractional_cosmology_findings/swarm_smy57uud3_m8/report.md`
- Statement lines: 40--58; proof lines: 108--385
- Full statement and proof are also reproduced in `results/census/NOT_FOUND_ITEMS.pdf` (search for the item ID).

### 32. B01-16-Theorem4.1 — tier C — wave 16, rank 72

**No scalar quantum-modular completion at low fractional orders**

- Source report: `results/census/sources/fractional_qseries_modular_findings_vi/swarm_smy5a3jpa_m2/report.md`
- Statement lines: 281--294; proof lines: 295--411
- Full statement and proof are also reproduced in `results/census/NOT_FOUND_ITEMS.pdf` (search for the item ID).

## Verdict protocol (per target)

For each target assign exactly one verdict:
- **VERIFIED** — the statement is correct as stated and the proof argument is complete (no gap; any routine details supplied).
- **VERIFIED WITH CORRECTION** — the statement is true but the proof text, a constant, a hypothesis, or a quantifier needs an explicit correction; record the exact corrected text/statement.
- **REFUTED** — the statement is false as stated; give an explicit counterexample and check it.
- **GAP** — the statement may be true but the proof has a gap that could not be repaired; say exactly where.

Deliverables per member (in `.ultramath/<swarm>/m<k>/`): `report.md` (statement restatement, independent derivation/check, verdict, corrections, exact line references) and `verdicts.tsv` with header `target_id<TAB>verdict<TAB>notes` and one row for your target; put scripts and their outputs in the same directory. Do not write to `results/`, `/opt/mathlib` or other members' directories.
