# PROOFCHECK WAVE 17B — results: second independent check of positions 8, 16, 24, 32 (27 Dec 2026)

Swarm `smy6cyq4v` (8 members, `deepseek/deepseek-v4.1-flash`, reasoning max, 150 steps, 300 minutes) ended **solved**: 8/8 members accepted. Two independent checkers re-examined each of the four wave-17 targets that were still in progress when wave 17B started (worklist `PROOFCHECK_WAVE17B_TARGETS.md`): positions 8, 16, 24, 32. They worked only from the source reports (not from wave-17 member m8's directory).

## Wave-17B verdicts

| pos | tier | target | checker | verdict |
|---:|:---:|---|---|---|
| 8 | A | FR-VI-T3.1 | m1 | **VERIFIED WITH CORRECTION** |
| 8 | A | FR-VI-T3.1 | m2 | **VERIFIED** |
| 16 | B | B08-37-Theorem1 | m3 | **VERIFIED WITH CORRECTION** |
| 16 | B | B08-37-Theorem1 | m4 | **VERIFIED WITH CORRECTION** |
| 24 | B | B05-30-Theorem | m5 | **VERIFIED WITH CORRECTION** |
| 24 | B | B05-30-Theorem | m6 | **VERIFIED WITH CORRECTION** |
| 32 | C | B01-16-Theorem4.1 | m7 | **VERIFIED** |
| 32 | C | B01-16-Theorem4.1 | m8 | **VERIFIED** |

## Cross-check against wave 17 (member m8)

| pos | target | wave 17 (m8) | wave 17B checkers | agreement |
|---:|---|---|---|---|
| 8 | FR-VI-T3.1 | VERIFIED | m1 VERIFIED WITH CORRECTION, m2 VERIFIED | Statement true in all three checks; m1 adds corrections (multiplicity wording at alpha=1, line 579, indentation at 0); m2 VERIFIED with line-579/494 wording notes. |
| 16 | B08-37-Theorem1 | VERIFIED | m3 VERIFIED WITH CORRECTION, m4 VERIFIED WITH CORRECTION | Statement/table/corollaries true in all three checks; m4 and m3 both add the Lemma 2.2 line 255 correction (C1 depends on n); m4 also qualifies Remark 3.2. |
| 24 | B05-30-Theorem | VERIFIED WITH CORRECTION | m5 VERIFIED WITH CORRECTION, m6 VERIFIED WITH CORRECTION | Statement true in all three checks; m5 (C1-C6) and m6 confirm and refine the wave-17 section 5 correction (Harnack/SMP, zero-Dirichlet mismatch). |
| 32 | B01-16-Theorem4.1 | VERIFIED | m7 VERIFIED, m8 VERIFIED | VERIFIED in all three checks; no correction (minor line 138 typo, Def 4.0 domain wording). |

## Verdict notes (verbatim from `verdicts.tsv`)

### FR-VI-T3.1 — pos 8, tier A

- **m1 — VERIFIED WITH CORRECTION:** Theorem 3.1 true; proof complete up to routine indentation at branch point 0; corrections: add "counted with multiplicity" at lines 320/641 (alpha=1 double zero at kappa=(sqrt2-1)^2 for a=1,b=2), replace <pi/2 by <=pi/2<pi at line 579, and state analyticity on Re lambda>0 with boundary indentation at line 552. No constant or hypothesis changes.
- **m2 — VERIFIED:** Theorem 3.1 (pos 8, statement report lines 290-341, proof 342-689): all steps re-derived; sympy identities OK; 60-dps boundary residual max 3.98e-57; transversality FD agrees to 1e-30; 1034-point argument-principle grid 0 mismatches; 16 root probes match; no counterexample or gap; only harmless wording slips at lines 494 and 579.

### B08-37-Theorem1 — pos 16, tier B

- **m3 — VERIFIED WITH CORRECTION:** Statement true and proof complete after correcting source line 255: C0,C1 are independent of eps but not of n (C1 depends on n and min gap); quantifier order fixes n first so conclusion unchanged. Independent SymPy/mpmath 146 checks pass and Lean core compiles.
- **m4 — VERIFIED WITH CORRECTION:** Theorem/table/corollaries verified; proof complete after two local proof-text repairs: (1) Lemma 2.2 line 255 C1 cannot be independent of n (take eps after fixing n); (2) Remark 3.2 lines 373-375 sign-change claim needs b!=1 and sin(pi a)sin(pi c)>0. No counterexample found; see report.md and audit_output.txt.

### B05-30-Theorem — pos 24, tier B

- **m5 — VERIFIED WITH CORRECTION:** Statement true; nonnegativity proof (Lemma 2.1, Prop 3.1, density extension, §4) verified line-by-line with symbolic/numerical checks; no counterexample. Corrections needed: (C1) add regularity hypothesis u,v∈C^1/AC to Lemma 2.1(3) and justify touching-support integrability (lines 133,194-220); (C2) line 244 "finitely many zeros"→a.e./distributional; (C3) line 352/376: Q(|u|)≤Q(u) is positivity-preserving Kato property, not full Markov property (unit contraction needs proof); (C4) line 352 G_0 is not the Dirichlet resolvent, irreducibility is correctly given at lines 376-378; (C5) line 352/382 Harnack/strong maximum principle for nonlocal Dirichlet forms needs absolute-continuity or kernel bounds; kernel −d_s d_r M_β(s,r)≍c|s−r|^{-1−2α}>0 on compacts supplies the repair; (C6) line 382 apply strong max principle locally on (0,T) to q∈X_α harmonic, q(T)=Q>0 excludes q≡0. See .ultramath/smy6cyq4v/m5/report.md, check.py, check_symbolic.py.
- **m6 — VERIFIED WITH CORRECTION:** Statement true (nonnegativity rigorous; strict positivity confirmed numerically for alpha in [0.51,0.99], gamma in [0.1,100]; no counterexample). Main correction: Lemma 5.1(3) l.352 states SMP only for zero Dirichlet endpoints, but completion l.382 applies it to q with q(T)=Q>0 (q not in X_{a,0}); replace with interior/nonlocal SMP via Beurling-Deny jump measure from Lemma 2.1(3) (and remove unsupported Harnack claim). Minor: l.347 equivalently, l.352 G_0 irreducibility wording, l.211 d_sM(s,T)=0, missing verify.py/verify_output.txt.

### B01-16-Theorem4.1 — pos 32, tier C

- **m7 — VERIFIED:** Statement lines 281-294 and proof 295-411 audited line by line; all constants, parity, cases and limits correct; reflection formula (4.1)/(3.2) re-derived and matched by quadrature to <=8e-16; D_h growth exponents confirmed symbolically and numerically (h=20..320); only auxiliary typo noted at line 138 (e^{-c/u} -> e^{-c/(2u)}, bypassable via absolute Fubini) and harmless domain wording in Def 4.0. See report.md and verify_*.py.
- **m8 — VERIFIED:** Independent audit (d7): statement lines 281-293 correct as stated, proof 295-411 complete. Re-derived reflection formula (3.2)/(4.1) and matched direct quadrature of (0.2) at 70 (x,alpha) pairs to <=1.5e-15; exact sympy check of constants 0.8/0.346/0.692/0.308 and F_beta(0),F_beta'(0) non-vanishing for 9 alpha in the strip; re-derived defect (4.12) and all three lambda-cases; direct-integral and series scans (h<=1280; kappa scan incl. resonant 2^lambda=1) give growth exponents 12-2Re(alpha), -1, -2 exactly and divergence for every fixed kappa. Classical alpha=11 gives kappa=-10 with degree-10 period polynomial (residual 7e-19), consistent with Remark 4.2. No counterexample; literature (Pastor 1603.06491 alpha>r/2=6; Bettin-Drappeau 2210.07854; Bringmann-Rolen 1409.3781) consistent. Minor text caveats only: line 138 e^{-c/u} should be e^{-c/(2u)} (aux Lemma 2.1(b)); Def 4.0 x^kappa defined for x>0 but (4.2) quantifies x in Q\{0}. See report.md and audit*.py/.out.

## Outcome for the four items

- `FR-VI-T3.1`: statement true; wave-17 entry stays VERIFIED with the noted corrections from wave-17B m1 (proof-text wording/multiplicity, not affecting the statement's truth under the conventional reading).
- `B08-37-Theorem1`: statement true; two local proof-text repairs (Lemma 2.2 line 255: C1 depends on n; Remark 3.2: needs b!=1 and sin(pi a) sin(pi c)>0).
- `B05-30-Theorem`: statement true; correction at source lines 376-384 (Beurling-Deny/Fukushima Harnack claim overstated; Lemma 5.1(3) zero-Dirichlet mismatch), plus m5's C1-C6 (Lemma 2.1(3) regularity, a.e. wording, Kato vs Markov, G_0 kernel, kernel-bound repair, local SMP on (0,T)) and m6's minor items.
- `B01-16-Theorem4.1`: statement true; no correction.

Consolidated erratum text for the monograph: `results/census/NOT_FOUND_ITEMS_ERRATA.md`.