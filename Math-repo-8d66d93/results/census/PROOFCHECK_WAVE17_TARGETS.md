# PROOFCHECK WAVE 17 — independent proofcheck of the 32 NOT FOUND items, tier A first (27 Dec 2026)

Scope: the **32 NOT FOUND items** of priority-audit waves 1–16 (see `results/census/NOT_FOUND_ITEMS.pdf`, 32 items),
ordered **tier A first** (12 tier-A items, positions 1–12), then tier B (13, positions 13–25), then tier C (7, positions 26–32).
The task is a *correctness* proofcheck, not a priority search: reconstruct each statement and proof from the definitions,
check every step, look for counterexamples and gaps, and give a verdict per item.

## Assignment (round-robin by position, 8 members)

| member | positions | targets (in order) |
|---|---|---|
| m1 | 1, 9, 17, 25 | B12-15-Theorem5.1, FR-V-T2.3, DG-VI-P4, B12-9-Theorem3.4 |
| m2 | 2, 10, 18, 26 | B12-13-Theorem3.3, FR-II-T3.4, B10-26-Result1, B03-14-Theorem4.3 |
| m3 | 3, 11, 19, 27 | B02-27-Theorem1, B12-37-Theorem2.2, B06-29-Theorem0.1, B04-29-Theorem2.2 |
| m4 | 4, 12, 20, 28 | B03-4-Theorem3.1, B12-39-Theorem4.1, B10-26-Theorem3.1, B06-17-Theorem1 |
| m5 | 5, 13, 21, 29 | B07-17-Theorem1, B02-27-Theorem2, FR-IV-T7.1, B04-17-Theorem1 |
| m6 | 6, 14, 22, 30 | DG-III-T5.1, B02-28-TheoremA, FR-III-T4.1, B05-28-Theorem2.1 |
| m7 | 7, 15, 23, 31 | B06-26-Maintheorem, B03-7-Theorem1.1, B05-27-Theorem3.3, B10-34-Theorem5 |
| m8 | 8, 16, 24, 32 | FR-VI-T3.1, B08-37-Theorem1, B05-30-Theorem, B01-16-Theorem4.1 |

Each member starts with tier-A work: positions 1–8 are tier A, and m1–m4 additionally hold positions 9–12 (tier A).

## Targets (worklist order; tier A first)

| pos | tier | ID | wave / rank | source report | statement lines | proof lines |
|---:|---|---|---|---|---|---|
| 1 | A | B12-15-Theorem5.1 | wave 5, rank 5 | `results/census/sources/fractional_qseries_modular_findings_ii/swarm_smy4wuytj_m8/report.md` | 397--433 | 434--455 |
| 2 | A | B12-13-Theorem3.3 | wave 5, rank 7 | `results/census/sources/fractional_qseries_modular_findings_ii/swarm_smy4wuytj_m6/report.md` | 473--515 | 516--626 |
| 3 | A | B02-27-Theorem1 | wave 5, rank 12 | `results/census/sources/fractional_qseries_modular_findings_v/swarm_smy591bsg_m4/report.md` | 17--25 | 277--308 |
| 4 | A | B03-4-Theorem3.1 | wave 7, rank 15 | `results/census/sources/riemann_hypothesis_findings_ii/swarm_smy55x32g_m4/report.md` | 184--245 | (within the statement range) |
| 5 | A | B07-17-Theorem1 | wave 7, rank 22 | `results/census/sources/riemann_hypothesis_findings_iv/swarm_smy594pev_m1/report.md` | 63--73 | 199--232 |
| 6 | A | DG-III-T5.1 | wave 10, rank 3 | `results/census/sources_vol1/smy3n6sgg/m2/report.md` | 302--425 | (within the statement range) |
| 7 | A | B06-26-Maintheorem | wave 12, rank 21 | `results/census/sources/fractional_quantum_mechanics_findings_iv/swarm_smy56e487_m3/report.md` | 44--81 | 363--394 |
| 8 | A | FR-VI-T3.1 | wave 13, rank 5 | `results/census/sources_vol1/smy3a7b4s/m6/report.md` | 290--341 | 342--689 |
| 9 | A | FR-V-T2.3 | wave 13, rank 12 | `results/census/sources_vol1/smy3a7b4s/m3/report.md` | 381--469 | (within the statement range) |
| 10 | A | FR-II-T3.4 | wave 13, rank 16 | `results/census/sources_vol1/smy3a7b4s/m5/report.md` | 286--392 | (within the statement range) |
| 11 | A | B12-37-Theorem2.2 | wave 16, rank 5 | `results/census/sources/fractional_qseries_modular_findings_iv/swarm_smy57ytle_m6/report.md` | 166--203 | 371--425 |
| 12 | A | B12-39-Theorem4.1 | wave 16, rank 10 | `results/census/sources/fractional_qseries_modular_findings_iv/swarm_smy57ytle_m8/report.md` | 620--647 | 648--649 |
| 13 | B | B02-27-Theorem2 | wave 5, rank 28 | `results/census/sources/fractional_qseries_modular_findings_v/swarm_smy591bsg_m4/report.md` | 32--41 | 194--275 |
| 14 | B | B02-28-TheoremA | wave 5, rank 29 | `results/census/sources/fractional_qseries_modular_findings_v/swarm_smy591bsg_m5/report.md` | 39--90 | 455--541 |
| 15 | B | B03-7-Theorem1.1 | wave 7, rank 43 | `results/census/sources/riemann_hypothesis_findings_ii/swarm_smy55x32g_m7/report.md` | 65--80 | 324--338 |
| 16 | B | B08-37-Theorem1 | wave 9, rank 32 | `results/census/sources/fractional_krein_space_findings_iii/swarm_smy5elw3c_m7/report.md` | 73--103 | 379--542 |
| 17 | B | DG-VI-P4 | wave 10, rank 41 | `results/census/sources_vol1/smy3n6sgg/m4/report.md` | 266--351 | (within the statement range) |
| 18 | B | B10-26-Result1 | wave 12, rank 31 | `results/census/sources/fractional_quantum_mechanics_findings_ii/swarm_smy530777_m2/report.md` | 23--42 | 144--237; 253--399 |
| 19 | B | B06-29-Theorem0.1 | wave 12, rank 38 | `results/census/sources/fractional_quantum_mechanics_findings_iv/swarm_smy56e487_m6/report.md` | 62--98 | 132--441 |
| 20 | B | B10-26-Theorem3.1 | wave 12, rank 42 | `results/census/sources/fractional_quantum_mechanics_findings_ii/swarm_smy530777_m2/report.md` | 144--152 | 153--237 |
| 21 | B | FR-IV-T7.1 | wave 13, rank 32 | `results/census/sources_vol1/smy3a7b4s/m2/report.md` | 479--526 | (within the statement range) |
| 22 | B | FR-III-T4.1 | wave 13, rank 36 | `results/census/sources_vol1/smy3a7b4s/m7/report.md` | 355--495 | (within the statement range) |
| 23 | B | B05-27-Theorem3.3 | wave 14, rank 19 | `results/census/sources/fractional_cosmology_findings/swarm_smy57uud3_m5/report.md` | 455--527 | (within the statement range) |
| 24 | B | B05-30-Theorem | wave 14, rank 24 | `results/census/sources/fractional_cosmology_findings/swarm_smy57uud3_m8/report.md` | 40--58 | 108--385 |
| 25 | B | B12-9-Theorem3.4 | wave 16, rank 44 | `results/census/sources/fractional_qseries_modular_findings_ii/swarm_smy4wuytj_m1/report.md` | 465--489 | 490--504 |
| 26 | C | B03-14-Theorem4.3 | wave 7, rank 46 | `results/census/sources/riemann_hypothesis_findings_ii/swarm_smy578f5e_m6/report.md` | 414--435 | 436--437 |
| 27 | C | B04-29-Theorem2.2 | wave 7, rank 47 | `results/census/sources/riemann_hypothesis_findings_v/swarm_smy59z6f0_m5/report.md` | 84--103 | 371--402 |
| 28 | C | B06-17-Theorem1 | wave 8, rank 46 | `results/census/sources/fractional_qft_string_findings_vii/swarm_smy570aac_m2/report.md` | 27--76 | 77--335 |
| 29 | C | B04-17-Theorem1 | wave 14, rank 33 | `results/census/sources/fractional_cosmology_findings_ii/swarm_smy5940yz_m1/report.md` | 74--112 | 131--328 |
| 30 | C | B05-28-Theorem2.1 | wave 14, rank 44 | `results/census/sources/fractional_cosmology_findings/swarm_smy57uud3_m6/report.md` | 69--110 | 148--426 |
| 31 | C | B10-34-Theorem5 | wave 16, rank 55 | `results/census/sources/fractional_qseries_modular_findings_iii/swarm_smy4yp98g_m3/report.md` | 283--290 | 226--282; 292--297 |
| 32 | C | B01-16-Theorem4.1 | wave 16, rank 72 | `results/census/sources/fractional_qseries_modular_findings_vi/swarm_smy5a3jpa_m2/report.md` | 281--294 | 295--411 |

## Target details (worklist order)

### 1. B12-15-Theorem5.1 — tier A — wave 5, rank 5

**Exact general-order determinant formula**

- Source report: `results/census/sources/fractional_qseries_modular_findings_ii/swarm_smy4wuytj_m8/report.md`
- Statement lines: 397--433; proof lines: 434--455
- Full statement and proof are also reproduced in `results/census/NOT_FOUND_ITEMS.pdf` (search for the item ID).

### 2. B12-13-Theorem3.3 — tier A — wave 5, rank 7

**Sharp remainder bounds and optimal truncation**

- Source report: `results/census/sources/fractional_qseries_modular_findings_ii/swarm_smy4wuytj_m6/report.md`
- Statement lines: 473--515; proof lines: 516--626
- Full statement and proof are also reproduced in `results/census/NOT_FOUND_ITEMS.pdf` (search for the item ID).

### 3. B02-27-Theorem1 — tier A — wave 5, rank 12

**Parity collapse for every odd level**

- Source report: `results/census/sources/fractional_qseries_modular_findings_v/swarm_smy591bsg_m4/report.md`
- Statement lines: 17--25; proof lines: 277--308
- Full statement and proof are also reproduced in `results/census/NOT_FOUND_ITEMS.pdf` (search for the item ID).

### 4. B03-4-Theorem3.1 — tier A — wave 7, rank 15

**Lacunary no-go**

- Source report: `results/census/sources/riemann_hypothesis_findings_ii/swarm_smy55x32g_m4/report.md`
- Statement lines: 184--245; proof lines: (within the statement range)
- Full statement and proof are also reproduced in `results/census/NOT_FOUND_ITEMS.pdf` (search for the item ID).

### 5. B07-17-Theorem1 — tier A — wave 7, rank 22

**Complete complex affine-ray determinacy criterion**

- Source report: `results/census/sources/riemann_hypothesis_findings_iv/swarm_smy594pev_m1/report.md`
- Statement lines: 63--73; proof lines: 199--232
- Full statement and proof are also reproduced in `results/census/NOT_FOUND_ITEMS.pdf` (search for the item ID).

### 6. DG-III-T5.1 — tier A — wave 10, rank 3

**Normal/shape spectrum at the unit circle**

- Source report: `results/census/sources_vol1/smy3n6sgg/m2/report.md`
- Statement lines: 302--425; proof lines: (within the statement range)
- Full statement and proof are also reproduced in `results/census/NOT_FOUND_ITEMS.pdf` (search for the item ID).

### 7. B06-26-Maintheorem — tier A — wave 12, rank 21

**Small-order Weyl law at fixed energy**

- Source report: `results/census/sources/fractional_quantum_mechanics_findings_iv/swarm_smy56e487_m3/report.md`
- Statement lines: 44--81; proof lines: 363--394
- Full statement and proof are also reproduced in `results/census/NOT_FOUND_ITEMS.pdf` (search for the item ID).

### 8. FR-VI-T3.1 — tier A — wave 13, rank 5

**Exact spectral boundary theorem for the Caputo aging law**

- Source report: `results/census/sources_vol1/smy3a7b4s/m6/report.md`
- Statement lines: 290--341; proof lines: 342--689
- Full statement and proof are also reproduced in `results/census/NOT_FOUND_ITEMS.pdf` (search for the item ID).

### 9. FR-V-T2.3 — tier A — wave 13, rank 12

**Existence**

- Source report: `results/census/sources_vol1/smy3a7b4s/m3/report.md`
- Statement lines: 381--469; proof lines: (within the statement range)
- Full statement and proof are also reproduced in `results/census/NOT_FOUND_ITEMS.pdf` (search for the item ID).

### 10. FR-II-T3.4 — tier A — wave 13, rank 16

**positive work-passive kernel with $E'<0$ somewhere**

- Source report: `results/census/sources_vol1/smy3a7b4s/m5/report.md`
- Statement lines: 286--392; proof lines: (within the statement range)
- Full statement and proof are also reproduced in `results/census/NOT_FOUND_ITEMS.pdf` (search for the item ID).

### 11. B12-37-Theorem2.2 — tier A — wave 16, rank 5

**Fractional q-Sturm–Liouville Dirichlet problem**

- Source report: `results/census/sources/fractional_qseries_modular_findings_iv/swarm_smy57ytle_m6/report.md`
- Statement lines: 166--203; proof lines: 371--425
- Full statement and proof are also reproduced in `results/census/NOT_FOUND_ITEMS.pdf` (search for the item ID).

### 12. B12-39-Theorem4.1 — tier A — wave 16, rank 10

**Multiplicative anomaly identity, all n and all 0<γ<n/2**

- Source report: `results/census/sources/fractional_qseries_modular_findings_iv/swarm_smy57ytle_m8/report.md`
- Statement lines: 620--647; proof lines: 648--649
- Full statement and proof are also reproduced in `results/census/NOT_FOUND_ITEMS.pdf` (search for the item ID).

### 13. B02-27-Theorem2 — tier B — wave 5, rank 28

**Sharp 2-adic valuation bound and normalized integrality**

- Source report: `results/census/sources/fractional_qseries_modular_findings_v/swarm_smy591bsg_m4/report.md`
- Statement lines: 32--41; proof lines: 194--275
- Full statement and proof are also reproduced in `results/census/NOT_FOUND_ITEMS.pdf` (search for the item ID).

### 14. B02-28-TheoremA — tier B — wave 5, rank 29

**Cusp asymptotics of the fractional q-Airy transform**

- Source report: `results/census/sources/fractional_qseries_modular_findings_v/swarm_smy591bsg_m5/report.md`
- Statement lines: 39--90; proof lines: 455--541
- Full statement and proof are also reproduced in `results/census/NOT_FOUND_ITEMS.pdf` (search for the item ID).

### 15. B03-7-Theorem1.1 — tier B — wave 7, rank 43

**Exact interpolation of compatible finite complex data**

- Source report: `results/census/sources/riemann_hypothesis_findings_ii/swarm_smy55x32g_m7/report.md`
- Statement lines: 65--80; proof lines: 324--338
- Full statement and proof are also reproduced in `results/census/NOT_FOUND_ITEMS.pdf` (search for the item ID).

### 16. B08-37-Theorem1 — tier B — wave 9, rank 32

**Complete index classification for the 2x2 Pick kernel**

- Source report: `results/census/sources/fractional_krein_space_findings_iii/swarm_smy5elw3c_m7/report.md`
- Statement lines: 73--103; proof lines: 379--542
- Full statement and proof are also reproduced in `results/census/NOT_FOUND_ITEMS.pdf` (search for the item ID).

### 17. DG-VI-P4 — tier B — wave 10, rank 41

**critical case $\alpha p=1$: multiscale reparametrization still collapses**

- Source report: `results/census/sources_vol1/smy3n6sgg/m4/report.md`
- Statement lines: 266--351; proof lines: (within the statement range)
- Full statement and proof are also reproduced in `results/census/NOT_FOUND_ITEMS.pdf` (search for the item ID).

### 18. B10-26-Result1 — tier B — wave 12, rank 31

**Exact local-current threshold**

- Source report: `results/census/sources/fractional_quantum_mechanics_findings_ii/swarm_smy530777_m2/report.md`
- Statement lines: 23--42; proof lines: 144--237; 253--399
- Full statement and proof are also reproduced in `results/census/NOT_FOUND_ITEMS.pdf` (search for the item ID).

### 19. B06-29-Theorem0.1 — tier B — wave 12, rank 38

**Sharp exterior asymptotics at α=1, d≥2**

- Source report: `results/census/sources/fractional_quantum_mechanics_findings_iv/swarm_smy56e487_m6/report.md`
- Statement lines: 62--98; proof lines: 132--441
- Full statement and proof are also reproduced in `results/census/NOT_FOUND_ITEMS.pdf` (search for the item ID).

### 20. B10-26-Theorem3.1 — tier B — wave 12, rank 42

**Local current iff symbol has no aliased modes outside J_R**

- Source report: `results/census/sources/fractional_quantum_mechanics_findings_ii/swarm_smy530777_m2/report.md`
- Statement lines: 144--152; proof lines: 153--237
- Full statement and proof are also reproduced in `results/census/NOT_FOUND_ITEMS.pdf` (search for the item ID).

### 21. FR-IV-T7.1 — tier B — wave 13, rank 32

**continuous order limit to \(\alpha=1\)**

- Source report: `results/census/sources_vol1/smy3a7b4s/m2/report.md`
- Statement lines: 479--526; proof lines: (within the statement range)
- Full statement and proof are also reproduced in `results/census/NOT_FOUND_ITEMS.pdf` (search for the item ID).

### 22. FR-III-T4.1 — tier B — wave 13, rank 36

**Failure of permanent arrest**

- Source report: `results/census/sources_vol1/smy3a7b4s/m7/report.md`
- Statement lines: 355--495; proof lines: (within the statement range)
- Full statement and proof are also reproduced in `results/census/NOT_FOUND_ITEMS.pdf` (search for the item ID).

### 23. B05-27-Theorem3.3 — tier B — wave 14, rank 19

**Monotonicity and sharp surface-gravity thresholds**

- Source report: `results/census/sources/fractional_cosmology_findings/swarm_smy57uud3_m5/report.md`
- Statement lines: 455--527; proof lines: (within the statement range)
- Full statement and proof are also reproduced in `results/census/NOT_FOUND_ITEMS.pdf` (search for the item ID).

### 24. B05-30-Theorem — tier B — wave 14, rank 24

**Positivity of the fractional de Sitter saddle**

- Source report: `results/census/sources/fractional_cosmology_findings/swarm_smy57uud3_m8/report.md`
- Statement lines: 40--58; proof lines: 108--385
- Full statement and proof are also reproduced in `results/census/NOT_FOUND_ITEMS.pdf` (search for the item ID).

### 25. B12-9-Theorem3.4 — tier B — wave 16, rank 44

**Fractional quantum modularity and cocycle**

- Source report: `results/census/sources/fractional_qseries_modular_findings_ii/swarm_smy4wuytj_m1/report.md`
- Statement lines: 465--489; proof lines: 490--504
- Full statement and proof are also reproduced in `results/census/NOT_FOUND_ITEMS.pdf` (search for the item ID).

### 26. B03-14-Theorem4.3 — tier C — wave 7, rank 46

**Exact shifted-progression classification**

- Source report: `results/census/sources/riemann_hypothesis_findings_ii/swarm_smy578f5e_m6/report.md`
- Statement lines: 414--435; proof lines: 436--437
- Full statement and proof are also reproduced in `results/census/NOT_FOUND_ITEMS.pdf` (search for the item ID).

### 27. B04-29-Theorem2.2 — tier C — wave 7, rank 47

**Critical Sobolev endpoint of the Beurling–Nyman annihilator**

- Source report: `results/census/sources/riemann_hypothesis_findings_v/swarm_smy59z6f0_m5/report.md`
- Statement lines: 84--103; proof lines: 371--402
- Full statement and proof are also reproduced in `results/census/NOT_FOUND_ITEMS.pdf` (search for the item ID).

### 28. B06-17-Theorem1 — tier C — wave 8, rank 46

**No finite interpolant for 0<α<2**

- Source report: `results/census/sources/fractional_qft_string_findings_vii/swarm_smy570aac_m2/report.md`
- Statement lines: 27--76; proof lines: 77--335
- Full statement and proof are also reproduced in `results/census/NOT_FOUND_ITEMS.pdf` (search for the item ID).

### 29. B04-17-Theorem1 — tier C — wave 14, rank 33

**First zero in the first lobe**

- Source report: `results/census/sources/fractional_cosmology_findings_ii/swarm_smy5940yz_m1/report.md`
- Statement lines: 74--112; proof lines: 131--328
- Full statement and proof are also reproduced in `results/census/NOT_FOUND_ITEMS.pdf` (search for the item ID).

### 30. B05-28-Theorem2.1 — tier C — wave 14, rank 44

**Caputo-fractional PBH evaporation**

- Source report: `results/census/sources/fractional_cosmology_findings/swarm_smy57uud3_m6/report.md`
- Statement lines: 69--110; proof lines: 148--426
- Full statement and proof are also reproduced in `results/census/NOT_FOUND_ITEMS.pdf` (search for the item ID).

### 31. B10-34-Theorem5 — tier C — wave 16, rank 55

**A genuinely non-O(1-q) rate on continuous data**

- Source report: `results/census/sources/fractional_qseries_modular_findings_iii/swarm_smy4yp98g_m3/report.md`
- Statement lines: 283--290; proof lines: 226--282; 292--297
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

Deliverables per member (in `.ultramath/<swarm>/m<k>/`): `report.md` (per-target statement restatement, independent derivation/check, verdict, corrections, line references) and `verdicts.tsv` with header `target_id<TAB>verdict<TAB>notes` and one row per target in worklist order. Do not write to `results/`, `/opt/mathlib` or other members' directories.
