# NOVELTY RE-AUDIT (tier A) — adversarial literature re-audit of 11 proofchecked tier-A NOT FOUND items (27 Dec 2026)

Scope: the **11 tier-A NOT FOUND items** of priority-audit waves 1–16 whose correctness proofcheck in wave 17 (`smy6br5yk`) is accepted (positions 1–7 and 9–12 of `PROOFCHECK_WAVE17_TARGETS.md`; the twelfth tier-A item, position 8 `FR-VI-T3.1`, is still being proofchecked and is not in this wave).
Each item was recorded **NOT FOUND** by its priority-audit wave — search-relative: no prior locator was found at that time. This wave is a *second, independent, adversarial literature search*: the job is not to re-prove the statement (that is done) but to try hard to find prior art that contains it, and to report honestly what the search finds.

Proofcheck status (wave 17, accepted): 8 VERIFIED, 3 VERIFIED WITH CORRECTION (the corrections are recorded below; the novelty question concerns the statement as proofchecked).

## Assignment (round-robin over the 11-item worklist, 8 members)

| member | worklist positions | targets (in order) |
|---|---|---|
| m1 | 1, 9 | B12-15-Theorem5.1, FR-II-T3.4 |
| m2 | 2, 10 | B12-13-Theorem3.3, B12-37-Theorem2.2 |
| m3 | 3, 11 | B02-27-Theorem1, B12-39-Theorem4.1 |
| m4 | 4 | B03-4-Theorem3.1 |
| m5 | 5 | B07-17-Theorem1 |
| m6 | 6 | DG-III-T5.1 |
| m7 | 7 | B06-26-Maintheorem |
| m8 | 8 | FR-V-T2.3 |

## Targets (worklist order)

| # | ID | wave / rank | source report | statement lines | proof lines |
|---:|---|---|---|---|---|
| 1 | B12-15-Theorem5.1 | wave 5, rank 5 | `results/census/sources/fractional_qseries_modular_findings_ii/swarm_smy4wuytj_m8/report.md` | 397--433 | 434--455 |
| 2 | B12-13-Theorem3.3 | wave 5, rank 7 | `results/census/sources/fractional_qseries_modular_findings_ii/swarm_smy4wuytj_m6/report.md` | 473--515 | 516--626 |
| 3 | B02-27-Theorem1 | wave 5, rank 12 | `results/census/sources/fractional_qseries_modular_findings_v/swarm_smy591bsg_m4/report.md` | 17--25 | 277--308 |
| 4 | B03-4-Theorem3.1 | wave 7, rank 15 | `results/census/sources/riemann_hypothesis_findings_ii/swarm_smy55x32g_m4/report.md` | 184--245 | (within the statement range) |
| 5 | B07-17-Theorem1 | wave 7, rank 22 | `results/census/sources/riemann_hypothesis_findings_iv/swarm_smy594pev_m1/report.md` | 63--73 | 199--232 |
| 6 | DG-III-T5.1 | wave 10, rank 3 | `results/census/sources_vol1/smy3n6sgg/m2/report.md` | 302--425 | (within the statement range) |
| 7 | B06-26-Maintheorem | wave 12, rank 21 | `results/census/sources/fractional_quantum_mechanics_findings_iv/swarm_smy56e487_m3/report.md` | 44--81 | 363--394 |
| 8 | FR-V-T2.3 | wave 13, rank 12 | `results/census/sources_vol1/smy3a7b4s/m3/report.md` | 381--469 | (within the statement range) |
| 9 | FR-II-T3.4 | wave 13, rank 16 | `results/census/sources_vol1/smy3a7b4s/m5/report.md` | 286--392 | (within the statement range) |
| 10 | B12-37-Theorem2.2 | wave 16, rank 5 | `results/census/sources/fractional_qseries_modular_findings_iv/swarm_smy57ytle_m6/report.md` | 166--203 | 371--425 |
| 11 | B12-39-Theorem4.1 | wave 16, rank 10 | `results/census/sources/fractional_qseries_modular_findings_iv/swarm_smy57ytle_m8/report.md` | 620--647 | 648--649 |

## Target details (worklist order)

### 1. B12-15-Theorem5.1 — Exact general-order determinant formula

- Priority-audit wave 5, rank 5; tier A. Proofcheck wave 17: **VERIFIED** (m1). Notes: Statement as stated; proof complete. Formula (5.2)/(5.3) re-derived and numerically checked: M-independence to 1e-40..1e-55 for n=2..8 (60 dps); exact gamma=1/2 values match to 1e-49..1e-52; independent differentiation of zeta(s) from Thm 3.1 decomposition matches to 1e-40; Remark 5.3 checked. Caveats: (2.3) lower bound x>=b-gamma+1 misses l=0 when gamma<1 (harmless); termwise differentiation relies on super-exponential coefficient decay; Imported Fact A not re-proved.
- Source report: `results/census/sources/fractional_qseries_modular_findings_ii/swarm_smy4wuytj_m8/report.md`; statement lines 397--433; proof lines 434--455.
- Full statement and proof: `results/census/NOT_FOUND_ITEMS.pdf` (search for the item ID).
- Earlier search record (priority audit, as recorded — a lead, not an exhaustive list): no prior for general 0<γ<n/2 found; closest: Dowker arXiv:1010.0566 (J. Phys. A 44 (2011) 115402), integer-order GJMS determinants on spheres, and archived B03-32 (γ=1/2)

### 2. B12-13-Theorem3.3 — Sharp remainder bounds and optimal truncation

- Priority-audit wave 5, rank 7; tier A. Proofcheck wave 17: **VERIFIED WITH CORRECTION** (m2). Notes: (3.12) constant 3/4 is false (missing factor 4 in line 529: 2^{2z+2s-r} pi^{2z+2s-r-2}=4(2pi)^{-2K+2s-r-1}); corrected constant 3 (or 2 with sharper sine bound). Explicit counterexample K=10 s=-1/2 r=1/5 t=4: |R|/t^{9.5}=2.45949e-10 vs RHS 2.29280e-10 (ratio 1.0727). (3.13) proof arithmetic wrong (C_*=20 works; line 582 integral 4sqrt(2pi C) not 4sqrt(C)); (3.14) constant corrected to 30/20 (or 60/40 with proved C_*=20); (3.15) true. Lemma 3.1 bound on |arg w|<pi false (|w^{-z}|=|w|^{-c_K}e^{y arg w}); theta=0 case valid and (3.9) follows from (3.10).
- Source report: `results/census/sources/fractional_qseries_modular_findings_ii/swarm_smy4wuytj_m6/report.md`; statement lines 473--515; proof lines 516--626.
- Full statement and proof: `results/census/NOT_FOUND_ITEMS.pdf` (search for the item ID).
- Earlier search record (priority audit, as recorded — a lead, not an exhaustive list): no prior for explicit sharp remainder bounds/optimal truncation found; closest Borel/transseries prior: Dorigoni–Kleinschmidt arXiv:2001.11035 §3.3 (CNTP 15 (2021) 1–57) and Broadhurst–Dorigoni arXiv:2507.21352; archived B03-30 gives only O(t^N) asymptotics

### 3. B02-27-Theorem1 — Parity collapse for every odd level

- Priority-audit wave 5, rank 12; tier A. Proofcheck wave 17: **VERIFIED** (m3). Notes: Lemmas 1-4 and mod-2 proof checked; matrix/cusp identities, q-product (1.1) to q^15, and exact Phi_N for N=3,5,7,9 verified (symmetry, reflection, valuation bound v2(a_ij)>=4|d-i-j|, integrality of R_N, both congruences). Relies on archived A1-A3; Phi_N(1,Y)=(Y-1)^d is a one-line consequence of A2 (d even). No corrections.
- Source report: `results/census/sources/fractional_qseries_modular_findings_v/swarm_smy591bsg_m4/report.md`; statement lines 17--25; proof lines 277--308.
- Full statement and proof: `results/census/NOT_FOUND_ITEMS.pdf` (search for the item ID).
- Earlier search record (priority audit, as recorded — a lead, not an exhaustive list): searched zbMATH (56 queries), Crossref (15), arXiv, web (6); closest Kronecker congruences mod p at prime level (Kronecker 1857; Igusa 1959; Cho-Koo-Park 2009; Betina-Lecouturier 2018 arXiv:1704.06941; Jung-Koo-Shin 2026) do not contain the odd-N mod-2 collapse; archive smy57ytle_m7 had only numerical N<=21

### 4. B03-4-Theorem3.1 — Lacunary no-go

- Priority-audit wave 7, rank 15; tier A. Proofcheck wave 17: **VERIFIED** (m4). Notes: Proof complete; minor caveat: line 213 "Let I_j be one of them" should be read over the full branching family to justify the 2^{j-J0+1} count at line 219; constant 8π is valid (not sharp); numerical and explicit nested-interval construction checks in check_b03_4.py.
- Source report: `results/census/sources/riemann_hypothesis_findings_ii/swarm_smy55x32g_m4/report.md`; statement lines 184--245; proof lines (within the statement range).
- Full statement and proof: `results/census/NOT_FOUND_ITEMS.pdf` (search for the item ID).
- Earlier search record (priority audit, as recorded — a lead, not an exhaustive list): B03-4 (smy55x32g_m4), Thm 3.1 lines 184-244; no closer prior in internal corpus and recorded zbMATH/web searches (search-relative)

### 5. B07-17-Theorem1 — Complete complex affine-ray determinacy criterion

- Priority-audit wave 7, rank 22; tier A. Proofcheck wave 17: **VERIFIED** (m5). Notes: Theorem 1 lines 63-73; proof lines 199-232 checked; residue/power-map argument complete; empty-multiset delta convention and removable-residue caveat only; numeric checks verify_target5*.py output.
- Source report: `results/census/sources/riemann_hypothesis_findings_iv/swarm_smy594pev_m1/report.md`; statement lines 63--73; proof lines 199--232.
- Full statement and proof: `results/census/NOT_FOUND_ITEMS.pdf` (search for the item ID).
- Earlier search record (priority audit, as recorded — a lead, not an exhaustive list): 18 zbMATH + 6 public-web queries + arXiv/Crossref attempts (429); no closer prior; archive smy58ipnt/m3 real-slope and smy578f5e/m3 cofinite-integer predecessors only

### 6. DG-III-T5.1 — Theorem 5.1 — Normal/shape spectrum at the unit circle

- Priority-audit wave 10, rank 3; tier A. Proofcheck wave 17: **VERIFIED WITH CORRECTION** (m6). Notes: Theorem 5.1 statement true: mu_0=2a-1, mu_1=0, mu_m=-[(m-1)(m+1)^{2a}+(m+1)(m-1)^{2a}]/(2m) (m>=2), mu_m(a;R)=R^{-2a}mu_m(a); checked symbolically (m=0..5 + general m) and with the full exact operator on a Fourier grid (m=0..6, a=0.1,0.25,0.5,0.7,0.9,1.0; O(eps^2) remainder confirmed). Proof-text correction needed at line 152 (and Lemma 2.2): exact preservation of the zero eigenvalue does NOT make Lemma 2.2's hypothesis (no first-order coupling out of the kernel) automatic, since E e_0=-h''/2 and E_{0,+-m}=m^2/4 != 0; what is true and sufficient is (2.7) for k,n!=0 (Daleckii-Krein on ker^perp, kernel exactly zero) plus the k=0 entry via L_0 psi=-E e_0: <e_0,f(L_eps)e_n>=-eps<psi,f(L_0)e_n>+O(eps^2)=eps q_a(0,n)E_{0n}+O(eps^2), confirmed numerically (d/d eps of e_0-coefficient = -1/2 for m=1, and mu_1=0).
- Source report: `results/census/sources_vol1/smy3n6sgg/m2/report.md`; statement lines 302--425; proof lines (within the statement range).
- Full statement and proof: `results/census/NOT_FOUND_ITEMS.pdf` (search for the item ID).
- Earlier search record (priority audit, as recorded — a lead, not an exhaustive list): Queries: arXiv "fractional curve shortening", "fractional curve shortening flow", "nonlocal curve shortening flow", "spectral fractional" "curve shortening" -> 0 hits; zbMATH "fractional curve shortening", "curve shortening" "fractional", "nonlocal curve shortening flow" -> only unrelated time-fractional Allen-Cahn/Langmuir and classical flows; Crossref "fractional curve shortening flow" -> classical curve-shortening chapters. Closest prior: classical alpha=1 circle spectrum 1-m^2 (Gage-Hamilton 1986; Grayson 1987); no prior mu_m(alpha) formula.

### 7. B06-26-Maintheorem — Small-order Weyl law at fixed energy

- Priority-audit wave 12, rank 21; tier A. Proofcheck wave 17: **VERIFIED WITH CORRECTION** (m7). Notes: True; proof complete after local text fixes: line 70 exponent should be (a/b)^{d/alpha+d/2}; line 391 parenthetical alternative insufficient, use archived E_0>κ bound (swarm_smy530777_m1 Thm 2(A),(5.5)) for N_alpha(E-epsilon)=0 when E-epsilon<=κ; line 308 2 should be 2^a absorbed in constant.
- Source report: `results/census/sources/fractional_quantum_mechanics_findings_iv/swarm_smy56e487_m3/report.md`; statement lines 44--81; proof lines 363--394.
- Full statement and proof: `results/census/NOT_FOUND_ITEMS.pdf` (search for the item ID).
- Earlier search record (priority audit, as recorded — a lead, not an exhaustive list): No prior found for fixed-energy small-order Weyl law N_alpha(E)=(1+o(1))W_alpha(E), |N_alpha/W_alpha-1|<=C alpha^\{3/4\}, lim alpha log N_alpha(E)=d log(E/kappa) (alpha->0, fixed E>kappa). Linkup/Crossref/zbMATH-index queries: small-order Weyl law fractional oscillator; fractional oscillator alpha->0 eigenvalue counting; small-order asymptotics fractional Laplacian logarithmic Laplacian; closest hits Feulefack-Jarohs-Weth, J. Fourier Anal. Appl. 28 (2022) art. 18, DOI 10.1007/s00041-022-09908-8 (bounded-domain small-order Dirichlet asymptotics), Frank, arXiv:1603.09736 / DOI 10.1515/9783110571561-007 (fixed-order semiclassical Weyl law), Geisinger, J. Math. Phys. 55 (2014) 011504, DOI 10.1063/1.4861935; archived vol II m1 only fixed-index clustering.

### 8. FR-V-T2.3 — Theorem 2.3 — Existence

- Priority-audit wave 13, rank 12; tier A. Proofcheck wave 17: **VERIFIED** (m1). Notes: Statement as stated; proof complete. Lemma 1.1 (1.5)/(1.6), energy identity (2.3)/(2.4), Lemma 2.3 bounds and Galerkin/Brouwer scheme re-derived and checked numerically (energy identity to machine precision; Galerkin residual 1e-17 for v^3, v/(1+v^2) nonmonotone, v|v|, v+|v|). Caveats: odd-case a priori estimate only sketched (mean zero replaces mean equation; no gap); typo in Lemma 1.3 line 185 ("ell_n(alpha)e0" for !=0).
- Source report: `results/census/sources_vol1/smy3a7b4s/m3/report.md`; statement lines 381--469; proof lines (within the statement range).
- Full statement and proof: `results/census/NOT_FOUND_ITEMS.pdf` (search for the item ID).
- Earlier search record (priority audit, as recorded — a lead, not an exhaustive list): zbMATH 16 + Crossref 6 queries: closest Belmekki-Nieto-Rodriguez-Lopez 2009 Bound. Value Probl. 2009 Art. 324561 DOI 10.1155/2009/324561 (Caputo periodic BVP), Momani-Ibrahim 2008 J. Math. Anal. Appl. 339 1210-1219 DOI 10.1016/j.jmaa.2007.08.001 (Weyl-Riesz integral equation), Kaslik-Sivasundaram 2012 Nonlinear Anal. Real World Appl. 13 1489-1497 DOI 10.1016/j.nonrwa.2011.11.013 (autonomous non-existence), Ma 2010 Nonlinear Anal. Real World Appl. 11 3316-3322 DOI 10.1016/j.nonrwa.2009.11.024 (integer friction oscillator), Si et al. 2025 Math. Methods Appl. Sci. 48 1037-1055 DOI 10.1002/mma.10371; no Weyl-periodic forced nonlinear-friction existence theorem found; target proof m3 Theorem 2.3 lines 383-469

### 9. FR-II-T3.4 — Theorem 3.4 — positive work-passive kernel with $E'<0$ somewhere

- Priority-audit wave 13, rank 16; tier A. Proofcheck wave 17: **VERIFIED** (m2). Notes: SymPy exact checks of G_* piecewise autocorrelation, integral 2, C_G and S_G formulas, omega0 values C=27/(8pi^2), E''=9/(4pi), S=(24pi-45sqrt3)/(8pi^2), E'=2-15sqrt3/(4pi)=-0.0674834<0; C_G>=0 gives work passivity; Cor 3.5 inequalities check. External P73-8 inputs and local-boundedness Sonine obstruction not re-proved.
- Source report: `results/census/sources_vol1/smy3a7b4s/m5/report.md`; statement lines 286--392; proof lines (within the statement range).
- Full statement and proof: `results/census/NOT_FOUND_ITEMS.pdf` (search for the item ID).
- Earlier search record (priority audit, as recorded — a lead, not an exhaustive list): zbMATH 10 + Crossref 4 queries: closest Holm-Holm 2017 J. Acoust. Soc. Am. 142 1888-1896 DOI 10.1121/1.5006059 (passive-media restrictions, complete monotonicity), Makris 2020 Meccanica 55 453-467 DOI 10.1007/s11012-020-01137-x; archived P73-8 Example 7.1 only gives E'>=0,E''<0 and §9.2 item 3 left reverse gap open (m5/references.md lines 20-26); explicit G_* autocorrelation gives C_G*>=0 but E'(2pi/3)=2-15 sqrt3/(4pi)<0; target m5 Theorem 3.4 lines 290-372

### 10. B12-37-Theorem2.2 — Fractional q-Sturm–Liouville Dirichlet problem

- Priority-audit wave 16, rank 5; tier A. Proofcheck wave 17: **VERIFIED** (m3). Notes: Diagonal Caputo formula, coefficient recurrence c_n=c0 mu^n/Gamma_q(alpha n+2), absolute convergence for |mu|<R_alpha, divergence for |mu|>=R_alpha, zero-free disk Gamma_q(alpha+2)<=R_alpha, and alpha=2 endpoint all checked; mpmath checks of Gamma_q, rho_n, continuation (2.2) and argument-principle zero count agree. Minor implicit circle radius in Lemma 3.2 is harmless.
- Source report: `results/census/sources/fractional_qseries_modular_findings_iv/swarm_smy57ytle_m6/report.md`; statement lines 166--203; proof lines 371--425.
- Full statement and proof: `results/census/NOT_FOUND_ITEMS.pdf` (search for the item ID).
- Earlier search record (priority audit, as recorded — a lead, not an exhaustive list): no closer prior found (arXiv/zbMATH/Crossref/Linkup 27 Dec 2026); closest Mansour, arXiv:1602.01500 / J. Fixed Point Theory Appl. 19 (2017) 1591–1612, DOI 10.1007/s11784-016-0331-y, Zbl 1386.39017 (mixed RL/Caputo qFSLP order 0<α<1); B12-37 report.md §2 lines 166–202 and §3.4 lines 371–430

### 11. B12-39-Theorem4.1 — Multiplicative anomaly identity, all n and all 0<γ<n/2

- Priority-audit wave 16, rank 10; tier A. Proofcheck wave 17: **VERIFIED** (m4). Notes: All steps of §§2-4 and the subtraction (4.10)-(4.14) checked; a_n formula reproduces a_2..a_10 and odd vanishing; independent direct analytic-continuation check of (4.13) agrees to ~1e-21 for n=2..5. Caveats: line 200 "equivalently in powers of L+c" misleading; (2.7) needs 1<=m<=N; line 459 typo "(3.3)"; archived (1.16)/(1.18) import verified numerically.
- Source report: `results/census/sources/fractional_qseries_modular_findings_iv/swarm_smy57ytle_m8/report.md`; statement lines 620--647; proof lines 648--649.
- Full statement and proof: `results/census/NOT_FOUND_ITEMS.pdf` (search for the item ID).
- Earlier search record (priority audit, as recorded — a lead, not an exhaustive list): no closer prior for general 0<γ<n/2 found (arXiv/zbMATH/Crossref/Linkup 27 Dec 2026); closest Dowker arXiv:1010.0566 / J. Phys. A 44 (2011) 115402 (integer-order GJMS determinants) and Aros–Bugini–Díaz–Zúñiga arXiv:2309.04471 / JHEP 12 (2023) 142; archived numerical observation B12-15 §9 lines 554–589; later duplicate proof B01-15 Theorem 1 lines 66–100; B12-39 report.md lines 620–690

## Verdict protocol (one verdict per target)

- **NOVELTY SURVIVES** — a genuine fresh search found no prior statement (or immediate corollary) of the result. Required: the list of sources queried with query strings and dates and hit counts, the candidates examined, and for each nearest candidate the reason it falls short (missing hypothesis, different object, weaker conclusion, …). Phrase the finding as “no prior found in searches of [sources] on [date]”, never as a proof of novelty.
- **PRIOR FOUND** — a publication states the result, or directly implies it (immediate corollary, or the same statement after an explicit change of notation/normalisation). Required witness: full locator (authors, title, journal or arXiv/DOI, theorem/proposition/equation/page) and an exact quote, or the short derivation showing it implies the item.
- **VARIANT FOUND** — prior art contains a special case, a general case, or an equivalent reformulation, but not the item as stated. Give the locator, the quote, the dictionary between the two statements, and what (if anything) remains new.
- **UNCERTAIN** — a candidate exists but is inaccessible or ambiguous; say what was verified and what remains open.

A finding without a witness does not count: a PRIOR/VARIANT verdict needs a locator and a quote; a NOVELTY SURVIVES verdict needs the query log and the candidate analysis.

## Search resources and rules

- Sources: zbMATH Open via `.skill/zbmath-query/scripts/zbmath.py` (see `.skill/zbmath-query/SKILL.md`; `search 'au:... ti:...'`, `show <Zbl/arXiv/DOI>`), arXiv (`https://arxiv.org/abs/<id>`, `/html/<id>`, `/pdf/<id>` via curl — the export API often returns 429), Crossref REST (`https://api.crossref.org/works/<doi>`, `works?query.bibliographic=...`), INSPIRE (`https://inspirehep.net/api/literature?q=...`), OEIS (`https://oeis.org/search?q=...&fmt=json`), and general web search where available.
- Use **fresh, different search terms** from the recorded search; search both the statement's keywords and the technical phrases a prior author would use (named objects, constants, the phenomenon). Read the full text of any candidate before classifying it.
- Record every query in `queries.txt` (source | query | date | hits). Respect 429 / Retry-After; do not hammer a site.
- Do **not** edit `results/`, `/opt/mathlib`, or other members' directories; write only under your own `.ultramath/<swarm>/m<k>/`.

Deliverables per member (in `.ultramath/<swarm>/m<k>/`): `report.md` (per target: the item as proofchecked, search strategy, queries and counts, candidates examined with quotes and locators, verdict and reasoning), `novelty.tsv` with header `target_id<TAB>verdict<TAB>witness` (witness = locator + short quote, or for NOVELTY SURVIVES a short summary such as `none found; 34 queries`) and one row per target in worklist order, and `queries.txt`.
