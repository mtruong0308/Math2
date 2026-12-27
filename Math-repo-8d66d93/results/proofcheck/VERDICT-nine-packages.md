# Consolidated verdict — nine-package re-verification (QM-1, PDE-2, GR-1, REL-4, DG-1, DG-2, RH-2, RH-3, REL-3)

**Compiled:** 26 Dec 2026, ~21:30 UTC; statuses updated 23:15 UTC; final end-to-end summary and leftovers added 22:35 UTC; fifth pass (round 6) applied 23:15 UTC; eighth pass (round 7) applied 23:55 UTC. **Swarms:** `smy4sv71j`
(ended solved: 4 accepted), `smy4umdjq` (ended solved: 8 accepted), `smy4uor0g` (ended solved:
8 accepted), `smy4wdui0` (ended solved: 4 accepted), `smy50njtl` (round 6: ended solved, 6 accepted; m5, m6 ended without a solution), `smy51q7xf` (round 7: ended solved, 8 accepted).

**Bottom line.** All nine packages: **VERIFIED WITH CORRECTION**. No numbered theorem,
proposition, lemma or corollary was found false; no counterexample to a numbered statement
exists; no unresolved gap was found. Every recorded defect is a local proof-text, wording,
cross-reference, attribution or numerical-reporting slip; none changes a theorem, constant
or threshold.

**Source copies — corrections applied (26 Dec 2026, passes ~21:50, ~22:05, ~22:10, ~22:27,
~23:10, ~23:20, ~23:45 UTC).** All corrections listed below have been applied to the ten
`source_report*.md` files in `results/proofcheck/`: 138 anchored edits in eight passes — 117 in
the seven saved pass-1..7 scripts, 6 filename fixes recorded only in the diff (QM-1 ×5 lines,
PDE-2 L636; the saved `apply_corr6.py` fails on replay at that duplicate anchor), and 15 in
pass 8 — 26 of the 138 are filename fixes. Pre-edit backups are in `.scratch/proofcheck_orig/`
and the unified diff is `results/proofcheck/corrections.diff` (10 files, 97 hunks, 974 lines;
verified by `patch -p1` against the backups, reproducing the current files exactly). The
read-only companion project's originals remain untouched.

**All rounds closed (22:30 UTC).** `smy4uor0g/m7` (REL-3, RH-2) was accepted at 22:30 UTC: both
packages re-checked line by line and numerically (a ~30-page report, ~40 independent checks);
the current files VERIFIED, the original snapshot VERIFIED WITH CORRECTION with all slips already
repaired in the current files; no new error in the current text, and its two literal caveats
(RH-2 Lemma 3.1 needs $c_0,c_\infty\ne0$; §4.4 needs $A_c\not\equiv0$) were applied as a fourth
pass (marked "4th pass"). `smy4uor0g/m4` (PDE-2, GR-1) was accepted at 22:10 UTC: it re-verified
every 21:43 edit with its own numerics, reproduced both shipped scripts byte for byte, found no
counterexample to any numbered statement, and flagged the third-pass items (marked "3rd pass").
The statement-level adversarial follow-up `smy4wdui0/m3` (RH-2, RH-3, REL-3) was accepted at
21:55 UTC: no counterexample to any numbered statement; its new REL-3 / RH-3-m3 wording items
were applied in the second pass (marked "2nd pass"). All four nine-package swarms have ended
solved; the three earlier-package checks (`smy4r9ix6`) are in `VERDICT.md`.

**Round 6 — post-correction audit (`smy50njtl`, started 22:52 UTC; ended solved 23:22 UTC).** An
eight-member swarm re-checked the corrected texts themselves and the diff: six reports accepted
— m2 (RH-2: 6/6 hunks OK, three packaged-file-name findings), m1 (QM-1 + REL-4: 16/18 hunks OK,
two PROBLEM findings), m3 (RH-3: 10/10 hunks OK, coupling consistent, several residual defects),
m8 (REL-3: 12/12 hunks OK), m7 (PDE-2: 7/7 hunks OK; GR-1: 7/8 hunks OK, one PROBLEM — a
retained false remainder, plus filename findings), m4 (DG-2: 5/5 hunks OK; DG-1: 2/3 hunks OK,
one PROBLEM — the first-pass justification at L147/L152 contained false claims); m5
(cross-cutting) and m6 (executable artefacts) ended without a solution. The round-6 findings
were applied in the **fifth, sixth and seventh passes**:
- QM-1: L225 no longer cites "the equivalent Volterra equation (1.8)" (tag (1.8) is the
  Mittag–Leffler definition) but writes the inline Volterra identity
  \(I_{0+}^{\alpha}({}^{C}D_{0+}^{\alpha}f)=f-f(0)\), equal to \(f-f(0)-tf'(0)\) for \(1<\alpha\le2\);
  the stale \(1<\alpha<2\) ranges were harmonised to \(1<\alpha\le2\) (L47, L95, L118, L225 twice,
  L379, L657); Open Point 1 (L893) now records that Proposition 4.3(3) proves
  \(|E_{\alpha}(-iy)|<1\) via (4.7) and Lemma 2.5.
- REL-4: eq. (5.5) now carries the omitted term \(O\bigl(s^{(1-3\alpha)/2}\bigr)\) (from the
  \(\sqrt{1+x}=1+\tfrac{x}{2}-\tfrac{x^2}{8}\) expansion of (5.4); the displayed "+O(1)" was
  false for \(\alpha<1/3\)).
- RH-3 m7: Cor. 10 now says "\(I\) around \(0\)" (was \(\gamma\)); Cor. 7 proof
  \(\chi\to\chi_1\) remnants fixed; the §4.3 \(\beta_0\) wording corrected.
- Packaged-file-name fixes: REL-4 and RH-2 (`source_verify.py`, `source_verification_output.txt`,
  `references_source.md`), RH-3 m3 and m7 (`source_verify_m3/m7.py`,
  `source_verify_m3/m7_output.txt`, `references_source_m3/m7.md`).
- GR-1: L350 remainder \(O(u^{-2q})\to O(u^{-9/2})\) (the retained \(O(u^{-2q})=O(u^{-6})\) was
  false at \(p=2\), \(q=3\) and contradicted the corrected L351); PDE-2 and GR-1
  packaged-file-name fixes (`source_verify_fractional_caputo.py`, `source_verification.py`,
  `source_verification_output.txt`, `references_source.md`).
- DG-1: L147/L152 reworded — the hypothesis is now \(E_{00}=0\) (with the exact zero eigenvalue
  of the actual family \(\widetilde\Delta_{w_\varepsilon}\) noted); L152 now says the metric
  perturbation does not preserve the zero eigenspace (\(Ee_0=\tfrac{m^2}{2}e^{im\theta}\ne0\)
  for \(h=e^{im\theta}\), \(m\ne0\)), that \(f(0)=0\) and \(E_{00}=0\) suffice, that the
  entry \(q_\alpha(0,1)=-1\) (\(k=0\)) is used below, and that for complex bookkeeping \(h\)
  the linear family \(L_0+\varepsilon E\) has an exact \(\ell^2\) zero eigenvector for
  \(|\varepsilon|<\tfrac12\); DG-1/DG-2 packaged-file-name fixes (`source_verify.py`,
  `source_verification.py`, `source_verification_output.txt`, `references_source.md`).

**Round 7 — seventh-pass re-check (`smy51q7xf`, started 23:26 UTC; ended solved, 8 accepted).** An
eight-member swarm re-verified the passes 5-7 edits, finished the structural and executable-
artefact audits round 6 lost, and reviewed all hunks: seven reports accepted — m4 (pass-5..7
edits in GR-1, RH-3, DG-1, DG-2, RH-2, PDE-2: 23/23 OK), m6 (executable artefacts post-pass-7:
19/19 scripts re-run byte-identically; cited names and numeric tokens audited), m1 (whole-file
consistency), m8 (semantic review of all 91 hunks), m2 (DG-1 Lemma 2.2 / (2.7) re-derived:
(E_{00}=0) right and sufficient), m7 (structural audit, pass-script census, leftovers audit),
m3 (QM-1 + REL-4 pass-5..7 edits: 11/11 OK), m5 (fresh-eyes correctness audit: no false numbered statement, 68 line witnesses, 0 failures).
Their findings were applied in the **eighth pass** and as record corrections:
- QM-1: Prop. 4.3 now states \(\omega\ne0\) (at \(\omega=0\), \(f\equiv1\) and the strict
  inequalities (4.13)/(4.14) fail); L796 adds the \(u_0<0\) symmetry
  \(|\varphi_\alpha(-y)|=|\varphi_\alpha(y)|\);
- REL-3 L1057 cites `references_source.md` (was `references.md`, the last unlisted filename);
- PDE-2: L635 bound \(5.3\times10^{-15}\to5.4\times10^{-15}\) (shipped max err \(5.33\times10^{-15}\));
  L592 drops the dangling "weaker";
- GR-1: L323 reads "first/second formula of (3.9)" (one tagged display); (3.11) L337 remainder
  sharpened to \(O(u^{-9/2})\);
- DG-1: Lemma 2.2 hypothesis adds \(L_0+\varepsilon E\le0\) for small \(|\varepsilon|\) (the literal
  derivative needs nonpositive spectrum; \(E_{00}=0\) alone admits positive eigenvalues); L152 adds
  the comma and "the first-order perturbation \(E\)"; L164 writes \(|n|^{2\alpha-2}\); L472
  "Negativity in (5.10)";
- RH-3 m3 L45 summary: extension holds "for \(s>1/2\)", failure at \(s\le1/2\) stated for supports
  with \(L>\log 2\) (Theorem 2.3(2)), no longer "exactly for \(s>1/2\)".
Record corrections: the anchored-edit count is restated (117 in the seven saved scripts + 6
filename fixes recorded only in the diff = 123 through pass 7, + 15 in pass 8 = 138; 26 filename
fixes); line refs corrected (REL-4 L472→L473, L485→L486; RH-3 m7 L446→L445); GR-1 open points are
§9; housekeeping lists the eight pass scripts.

## Final end-to-end summary

**Scope.** Nine theorem packages, each a `source_report*.md` plus scripts/outputs under
`results/proofcheck/`: QM-1, PDE-2, GR-1, REL-4, DG-1, DG-2, RH-2, RH-3 (two coupled files,
`source_report_m7.md` + `source_report_m3.md`), REL-3. They were copied read-only from the
companion project `p-46c6b8f0e0c343cdae67c8c4dd7fd61a`; the copies here are the ones that were
corrected. (The earlier trio QM-2, OP-1, PDE-1 is covered by `VERDICT.md`.)

**Rounds** (all six rounds ended solved; every member report was read and re-checked before its verdict):

| swarm | shape | outcome |
|---|---|---|
| `smy4sv71j` | first nine-package sweep: DG-1/DG-2, QM-1/REL-3, RH-3+RH-2+GR-1, plus a reproducibility audit | 4 accepted; 4 directions abandoned at 19:25 UTC |
| `smy4umdjq` | one member per package, line-by-line proof check | 8/8 accepted (one first rejection, a λ_min step, fixed) |
| `smy4uor0g` | adversarial falsification-first per package (m3–m7), plus numerical/reproducibility audit (m8), prior-report audit (m2) and cross-package dependency/non-vacuity audit (m1) | 8/8 accepted (two first rejections for overclaimed "VERIFIED", fixed) |
| `smy4wdui0` | statement-level adversarial falsification of all nine (m1–m3) plus a Lean cross-check (m4) | 4/4 accepted |
| `smy50njtl` | round 6: post-correction audit of the corrected files and `corrections.diff` (per-package truth checks, coupled-pair consistency, structural diff checks, executable artefacts) | ended solved: 6 accepted (m1, m2, m3, m4, m7, m8); m5 and m6 ended without a solution |
| `smy51q7xf` | round 7: seventh-pass re-check — pass-5..7 edits, structural audit, executable artefacts, whole-file consistency, semantic review of all hunks, DG-1 lemma, fresh-eyes | 8/8 accepted (m1–m8) |

**Outcome.** All nine packages: **VERIFIED WITH CORRECTION**. No numbered theorem, proposition,
lemma or corollary is false as stated; no counterexample to a numbered statement was found; no
unresolved gap remains in the current text. Every defect found is a local proof-text, wording,
cross-reference, attribution or numerical-reporting slip; every such slip with mathematical
content has been applied (the wording-only items judged cosmetic are listed under leftovers),
including the slips that sat in the original snapshots (e.g. REL-3
(7.8) τ_c power and §9 table, RH-2 Counterexample 4.3 logic, QM-1 cross-references, GR-1
R^{a_0−3}, PDE-2 Lemma 2.2 and Lemma 2.4, DG-1/DG-2 hypothesis wording).

Round 6 (post-correction audit) re-checked the corrected texts and the diff itself; it found a
handful of residual slips — a wrong cross-reference introduced in pass 1 (QM-1 L225), stale
α=2 ranges and a stale open point in QM-1, an omitted O(s^{(1−3α)/2}) term in REL-4 (5.5), the
Cor. 10 interval and χ→χ₁ remnants in RH-3 m7, packaged-file-name mismatches — all applied in
the fifth pass. A sixth pass (round-6 m7) fixed the retained GR-1 remainder at L350,
O(u^{−2q}) → O(u^{−9/2}) (false at p=2, q=3), and the remaining packaged-file names in PDE-2
and GR-1. A seventh pass (round-6 m4) rewrote the DG-1 Lemma 2.2 justification at L147/L152
(the hypothesis is E_00=0; the linear family L_0+εE has a positive eigenvalue for real metric
perturbations; the entry q_α(0,1)=−1 is used; m≠0) and fixed the DG-1/DG-2 file names.
Round 7 (seventh-pass re-check) yielded the eighth pass: QM-1 Prop. 4.3 ω≠0 and L796, REL-3
L1057, PDE-2 L635/L592, GR-1 L323/L337, DG-1 L147/L152/L164/L472, RH-3 m3 L45; record counts
and line refs were corrected (138 anchored edits, 26 filename fixes, 97 hunks).

**Artefacts.** `corrections.diff` (10 files, 97 hunks, +124/−122, 974 lines, 101,381 bytes),
produced by eight anchored pass scripts and verified by `patch -p1` against the pristine backups
in `.scratch/proofcheck_orig/`; 138 anchored edits in eight passes (117 in the seven saved
pass-1..7 scripts, 6 filename fixes recorded only in the diff, 15 in pass 8), 26 filename fixes
in all. Lean
cross-checks produced during the rounds: `QM1_Toeplitz.lean` (`smy4wdui0/m4`) and `RH2_core.lean`
(`smy4umdjq/m7`) — both compile, no `sorry`, axioms `[propext, Classical.choice, Quot.sound]`;
they remain in their `.ultramath/` member directories.

**Remaining leftovers.**

*Not applied on purpose — cosmetic wording/notation only (no formula, constant, hypothesis or
claim); a few are proof-detail remarks rather than wording (RH-3 m3 L328, L472–477; RH-3 m7
Prop. 9 — conclusions true):*
- DG-2: the $V_1$ shorthand (L103); the "±∞" phrasing (L151); the Prop. 6.2 "brief remark" sketch.
- PDE-2: collective "(1.7)" reference wording (L226).
- GR-1: the $f$-overload in Prop. 4's proof (L321; $f(r)=r-\alpha(r)$ is defined in (1.4)).
- REL-4: the $k\cdot U=s'$ convention remark (L473), the (6.4) citation (L486), and the α=1
  cut-plane domain convention (stated at L181; the (L$_\alpha$) display near L258 has no
  cut-plane clause, and principal-cut-plane wording also occurs at L186/L201/L246/L267; at α=1
  the principal power $s^\alpha=s$ is entire and the restriction is unnecessary; cosmetic,
  reclassified from "accepted" to leftover in round 6).
- DG-1: projection-vs-normal-velocity wording (L315–320), "Equivalently" (L332).
- RH-2: the $A=\sqrt2$ exceptional-case wording (L783), the Dirichlet-coefficient list wording
  (L803).
- RH-3 m3: L100 (pole read via the termwise shift), L328 subspace step (proof detail), L535
  "necessary", L472–477 Cesàro block estimate (proof detail; the word "shell" is not in the
  file). (Pass 8 replaced L45's "exactly for $s>1/2$" by the proved statement; round-7 m5 notes
  the original claim was in fact true — for $L\le\log 2$ the archimedean term is already
  unbounded on $H^s$, $s\le1/2$, numerical witness — but the written proof covers only $L>\log2$.)
- RH-3 m7: Prop. 9 domain sentence / two-sided endpoint bound (proof detail), L445 pole-line
  wording, L109 monotone convergence, L105 wording; plus the Cor. 4 $(1-\chi)u$ proof step
  (recorded in round 6, previously unlisted; proof valid as written).
- REL-3: L193 forward reference (the lemma follows two lines later); `verify_kinetic.py` /
  `verify_output.txt` names (the script was not renamed).

*Avoided because it would require renumbering:*
- REL-3's missing tag (8.17) between (8.16) and (8.18); (8.18)/(8.19) are cited by number.

*Reported in round 6 and not applied (wording-level):*
- REL-3 L377: the written $\phi_\alpha'(s/\tau_c)\sim-\frac{\alpha}{\Gamma(1+\alpha)}(s/\tau_c)^{\alpha-1}/\tau_c$
  mixes the argument-derivative convention of Lemma 2.1 (if $\phi_\alpha'$ means $d/dz$, the
  trailing $1/\tau_c$ belongs to $d/ds$); either reading leaves $AC_{\rm loc}$ unchanged
  (pre-existing, not patched).

*Recorded but not applied because its premise is wrong:*
- m4's GR-1 justification "ψ_s+|x|² is again a solution since (−Δ)^{s/2}|x|²=0". The normalisation
  ψ_s→0 at ∞ was applied instead; for 0<s<2 the pairing ∫|x|²(−Δ)^{s/2}φ dx diverges at ∞ in R²
  (|x|²(−Δ)^{s/2}φ ~ c|x|^{−s}), so the operator is not defined on quadratics by the naive S'
  pairing. The unambiguous kernel elements (constants; affine for s>1) are killed by Δ, so
  (5.1)–(5.4) were invariant anyway.

*Package-level items that were never assertions and were not audited:*
- each report's own open-points section (the table's last column), in particular RH-2 §6.2–6.3
  (qualitative no-go remarks) and RH-3 §4 (model constructions); the external classical inputs
  (e.g. the Weil positivity criterion, standard Caputo/RL theory, the Riemann–von Mangoldt count)
  were accepted as cited; all numerics are corroboration, not proof.

*Housekeeping / follow-ups:*
- Committed locally on `main`: `942fc68` (passes 1–4), `a81f42c` (5th), `8a3d063` (6th),
  `e6d8029` (7th), `9d2deba` (8th) and `55c0044` (round-7 record); `origin/main` is `be42ddf`
  (533 commits behind local `main` at `55c0044`), the platform GitHub connector is not
  connected and the VM has no push credentials, so nothing is pushed. A refreshed zip in
  `results/` carries the commit patches and the corrected files.
- Backups and the eight pass scripts live in `.scratch/` (`proofcheck_orig/`,
  `apply_corr.py`, `apply_corr2.py` … `apply_corr8.py`); note the saved `apply_corr6.py` fails on
  replay at its duplicate PDE-2 anchor (its six edits and six previously unscripted filename
  fixes are in the diff; see Round 7); keep them until no longer needed.
- The companion project's originals are untouched, so any later use of these packages should take
  the corrected copies here or apply `corrections.diff`.
- The `verification_report*.md` files shipped with the packages are stale (they predate both the
  snapshot and these corrections); their errors are recorded in the per-package sections above.

## Table

| Package | Verdict | Accepted corrections (line refs are to `source_report*.md`) | Remaining open items |
|---|---|---|---|
| QM-1 | VERIFIED WITH CORRECTION | L33 "(Corollary 2.5)"→Cor 2.6; L34 "(Proposition 2.6 and 2.7)"→Props 2.7+2.8; Prop 4.3(3) L792 criterion "f≠±1"→|f|≠1 and L794 proves it only near t=0 — repair: |E_α(−iu)|<1 ∀u≠0 (dilation + Lemma 2.5), also settles strict part of Open Point 1; (3.13) L603–609 extra 1/L; Thm 4.2 L695 "analytic continuation" unjustified; α=2 range gaps (Def 1.1, Prop 2.1); Thm 2.4 "More precisely" needs A≠0; 5th pass (round 6, m1): L225 reference (1.8)→inline Volterra identity, α=2 ranges harmonised (L47, L95, L118, L225, L379, L657), Open Point 1 (L893) updated; 8th pass (round 7): Prop. 4.3 adds ω≠0, L796 symmetry clause | Source Open Points: extrema of |E_α(−iy)| (monotonicity open), CP order threshold (1,3/2), unbounded operators |
| PDE-2 | VERIFIED WITH CORRECTION | Lemma 2.2 L173: p_α IS the inverse α-stable subordinator density at time 1 ("not" sentence false; Lévy density is the stable subordinator itself); L205 O(δ) bound δ|f'(0)|/12 (not δ/12∫|f'|); (3.13) L317 ∂_y h_π→∂_y h_t; §5: L636 (4/π)^{−1}→(4/π), L637 6.99e−6, L638 <10^{−8} only δ≤0.1, p=1 ~3e−4; L592 "sixfold"; L8 Cor 4.3→4.2; L198 sketch step; L402 regular λ; L226 "(1.7)"; 3rd pass (smy4uor0g/m4): Lemma 2.4 proof sentence (δf′(0) terms add to +δf′(0)/12, not cancel); Remark 3.1 cites local uniform convergence q_t→G_α and strict decrease of G_α; 6th pass (round 6, m7): 7/7 hunks OK; filenames fixed (source_verify_fractional_caputo.py, source_verification_output.txt); 8th pass (round 7): L635 5.3e−15→5.4e−15, L592 drops "weaker" | §6 open points only |
| GR-1 | VERIFIED WITH CORRECTION | L640 a_0−2→a_0−3 (=s−7; cubic odd cancels); Thm 2 s→2⁻: missing O(1) constant (m/π)(γ_E−ln2); (6.2) remainder not uniform for R↓a (disk indicator) → R→∞ or R≥2a; Prop 5 p=2 error order repair; undefined labels L102 "(1.1c)", L323 "(3.9a)/(3.9b)"; L268 citation; L321 f overload; L531 ψ_s normalisation (applied 3rd pass: ψ_s→0 at ∞, = −2c_{2,s}∫κ(y)|x−y|^{s−2}); script centre 5.38853 vs 5.401273; 6th pass (round 6, m7): L350 remainder O(u^{−2q})→O(u^{−9/2}); filenames fixed; 8th pass (round 7): L323 formula wording, L337 O(u^{−4})→O(u^{−9/2}) | §9 open points only |
| REL-4 | VERIFIED WITH CORRECTION | Eq (5.5) L419: +O(log s) false — second term −(|x|/2)√(wτ^α/η)τ^{−α}s^{(1−α)/2} + ((α−1)/2)log s, remainder Θ(s^{(1−α)/2}); (5.4) sharp error ½τ^{−α}s^{−α}; L270 Re s^α=0 at α=1,σ=0 → "nonnegative"; L109 "Remark 5.4" dangling; α=1 domain convention; L485/L472 citations; 5th pass (round 6, m1): (5.5) gains +O(s^{(1−3α)/2}); filenames fixed | §8 open points only |
| DG-1 | VERIFIED WITH CORRECTION | Lemma 2.2 L147/152: "no first-order coupling out of the kernel" not automatic — E e_0=(m²/2)e^{imθ}≠0, only E_00=0; (2.7) valid via exact-zero-eigenvalue/resolvent argument; complex-h step not symmetric (bookkeeping); Thm 4.1 endpoint [0,T_α) regular, (4.3) 0/0 at T_α; L365 typo e_{im}→e^{imθ}; minor L315–320/L332; 7th pass (round 6, m4): L147/L152 justification rewritten (hypothesis E_00=0; linear family not L_0+εE for real h; q_α(0,1)=−1 used; m≠0); filenames fixed; 8th pass (round 7): hypothesis adds L_0+εE≤0, L152 wording, L164 |n|^{2α−2}, L472 "Negativity" | §8 open points only |
| DG-2 | VERIFIED WITH CORRECTION | Cor 5.2 L528 final sentence → 5-row case table; Thm 3.2 Laplace needs exponential order (Gronwall) + u≠0; Thm 3.4 λ≠0 vs analytic near 0 wording; Prop 3.6 XY≠YX unused; §1.2 L64 AC wording insufficient; L325 "(3.13)"→item-3 display; minor L151/L103/Prop 6.2 sketch; 7th pass (round 6, m4): 5/5 hunks OK; filenames fixed (source_verification.py, source_verification_output.txt, references_source.md) | §8 open points only |
| RH-2 | VERIFIED WITH CORRECTION | §7 L815 error rate: max 3.56e−7 (not ~10^{−7}); L701 O(t^{−2}) swamps its own −¼t^{−3/2} main term → O(t^N); L752 "zeros only for complex s" → within strip (real zeros s=2(1+α+k)>2); L538 biconditional wording; L803/L783 minor; 4th pass (smy4uor0g/m7): Lemma 3.1 needs c_0,c_∞≠0, §4.4 needs A_c≢0. Prior report's "citation swap" is wrong (L185 correct). Lean core: RH2_core.lean; 5th pass (round 6, m2): filenames fixed (source_verify.py, source_verification_output.txt, references_source.md) | §6.2–6.3 qualitative no-go; §8 |
| RH-3 (coupled m7+m3) | VERIFIED WITH CORRECTION | m3: L81 bottom/top swap; L368 3/5 strip→1/2+r_0<a; L558 log³ not logarithmic; L343 "entire extension"; L29 circular wording; L347 comparison series; L328/L100/L535/L247/L472–477; packaging. m7: L424 cutoff-support split; L289 homogeneity δ^{(k)}; L608 §4.3 heading; Cor 4 (1−χ)u step; L397–403 1/conj(s−ρ₀); Prop 9 domain, endpoint lower bound, L505/L583/L446/L109/L105; packaging; 2nd pass (smy4wdui0/m3): m3 termwise display missing n^{−1/2}; 5th pass (round 6, m3): m7 Cor. 10 interval around 0, χ→χ₁ remnants in Cor. 7 proof, β₀ wording; filenames fixed (m3, m7); 8th pass (round 7): m3 L45 summary restricted | §4 models; Weil/Bochner–Schwartz labelled external |
| REL-3 | VERIFIED WITH CORRECTION | L758 (7.8) τ_c^{1−α}→τ_c^{α−1}; L1020 table γ_p^{−1/α}→γ_p^{−α}; C3 L377 ill-typed sentence; C4 L812 domination bound; C5 L818 Nⁱ=0 caveat; tag (8.17) missing; L134 1/Γ(1−α); L1041 "symbolic"/τ_c≡1; L193 forward ref; 2nd pass (smy4wdui0/m3, adversarial): abstract item 5 event condition; (3.10) absolute O(t^{−2α}) needs f₀ bounded along the characteristic; Thm 4.1 transforms f_eq too; Prop 8.3(i) failure on a right neighbourhood of t'=0, not pointwise at every t'>0; (8.19) needs h₀(p)≠0; 8th pass (round 7): L1057 references_source.md | §10 open problems |

## Per-package detail and sources

### QM-1 — reports accepted: smy4sv71j/m1, m7; smy4umdjq/m5; smy4uor0g/m1, m2, m8; smy4wdui0/m1, m4
1. §0 summary L33: "(Corollary 2.5)" → **Corollary 2.6** (line 376; no Cor. 2.5).
2. §0 summary L34: "(Proposition 2.6 and 2.7)" → **Propositions 2.7 and 2.8** (lines 408, 435).
3. Prop. 4.3(3) L792: "f(t) ≠ ±1" is only sufficient; matrices differ iff **|f(t)| ≠ 1**. Proof L794 gives |f|≠1 only near t=0. Repaired by **Lemma L**: |E_α(−iu)| < 1 for all real u≠0 (|φ(u₀)|=1 forces e^{−iu₀λ} const μ-a.e., so |φ(nu₀)|=1 ∀n, contradicting Lemma 2.5 (2.8) along y=n|u₀|). Also settles the strict inequality of Open Point 1 (line 891).
4. Eq. (3.13) L603–609: extra factor 1/L in the last equality; S_f = ∂_t|ψ_k|² since |ψ_k|²=|f|²/L.
5. Thm. 4.2 proof L695: "analytic continuation" unjustified — use F(s)=∫e^{−sλ}dμ analytic on Re s>0, identity theorem, dominated convergence at s=ε+iu.
6. Def. 1.1 (L52–72) and Prop. 2.1: ranges 0<α<1, 1<α<2 omit α=2 used by Thm 2.3/2.4/Cor 2.6 (formula correct at α=2, κ(2)=1/6).
7. Thm. 2.4 item 2: "More precisely … forces α=1" carries the item hypothesis A≠0 (A=0: U≡I).
8. Prop. 2.1 proof L223: "uniqueness follows from (1.10)" is a sketch (uniqueness is from the Volterra equation).
9. Packaging: text cites verify.py / verify_output.txt at L39, 404, 465, 636, 863; packaged files are source_verify.py / source_verify_output.txt.
10. **5th pass** (round 6, smy50njtl/m1, accepted 23:05 UTC): the pass-1 fix of item 8 had introduced a wrong reference — L225 cited "the equivalent Volterra equation (1.8)", but (1.8) is the Mittag–Leffler series definition and no Volterra equation is tagged in the file; now written as the inline identity \(I_{0+}^{\alpha}({}^{C}D_{0+}^{\alpha}f)=f-f(0)\) (equal to \(f-f(0)-tf'(0)\) for \(1<\alpha\le2\)). Stale α=2 ranges harmonised: L47, L95, L118, L225 (twice), L379 (Cor. 2.6 "(and zero first derivative if 1<α<2)"), L657 all now \(1<\alpha\le2\). Open Point 1 (L893) rewritten: the strict inequality \(|E_\alpha(-iy)|<1\) is now proved in Prop. 4.3(3) (via (4.7) and Lemma 2.5); only the characterization of the extrema remains open. (Not patched: the frequency caveat ω≠0 at L794/796 — ω>0 is understood in the two-level setup.)
Non-sharpness remarks (not errors): O(t^{3α}) true, O(t^{4α}) sharp; |E_α(−iy)|² not globally monotone for α=0.7–0.9 (observation).
11. **8th pass** (round 7): Prop. 4.3 statement adds \(\omega\ne0\) (at \(\omega=0\): \(y=0\), \(f\equiv1\), so \((1+|f|^2)/2<1\) fails); L796 adds the \(u_0<0\) symmetry \(|\varphi_\alpha(-y)|=|\varphi_\alpha(y)|\) for the contradiction argument. (Not changed: L225 parenthetical is correct as stated; the missing 0+ subscript is notational; RH-2 L752's "noninteger" qualifier is needed for \(A_\alpha\).)
Lean: QM1_Toeplitz.lean formalises Counterexample 4.4's algebraic core ((4.19), (4.20), positivity, (−iy)^6=−y^6); axioms [propext, Classical.choice, Quot.sound].

### PDE-2 — accepted: smy4sv71j/m7; smy4umdjq/m6; smy4uor0g/m1, m2, m8
1. Lemma 2.2 proof sketch L173: the sentence "it is **not** the inverse α-stable subordinator density" is false — p_α **is** that density (at time 1). α=1/2: E_1=√2·M_1 (M_1 Brownian max) has density π^{−1/2}e^{−s²/4}; the cited (2√π)^{−1}s^{−3/2}e^{−1/(4s)} is the α-stable subordinator itself. references_source item 5 already says "inverse α-stable subordinator density".
2. Lemma 2.4 L205: O(δ) term = −δ f'(0)/12, bound δ|f'(0)|/12 (or δ∫|f''|/12); "δ/12∫|f'|" invalid (|f'(0)| ≰ ∫|f'|).
3. Eq. (3.13) L317: with h_t(s,y)=h_π(t^α s,t^{α/2}y), ∂_y h_π(t^α s,t^{α/2}y) reads ∂_y h_t (else off by t^{−α/2}).
4. §5: L636 (4/π)^{−1}→(4/π); L637 "10^{−6}" → block [5] max 6.99e−6; L638 "<10^{−8}" only δ≤0.1 (2.46e−6 at δ=0.2), p=1 "~10^{−5}" → ~3e−4 (2∫G=1.9997191342).
5. L592 "sixfold"; 6. L8 "Corollary 4.3"→Corollary 4.2; 7. L198 Lemma 2.3 sketch step; 8. L402 Remark 3.1 needs λ regular value of G_α; 9. L226 collective "(1.7)".
10. **3rd pass** (smy4uor0g/m4, accepted 22:10 UTC). (a) Lemma 2.4 proof sentence: subtracting the even-subsequence Euler–Maclaurin expansion leaves $+\delta f'(0)/12+O(\delta^3)$, not "cancels the $\delta f'(0)/12$ term" (the terms add: $-\delta f'(0)/12$ and $-2\delta f'(0)/12$); zero for even $f$ because then also $f'''(0)=0$. Checked on $\sum_{n\ odd}e^{-n\delta}=1/(2\sinh\delta)=1/(2\delta)-\delta/12+\dots$ with $f'(0)=-1$. (b) Remark 3.1: pointwise $q_t\to G_\alpha$ plus $|q_t|\le CG_\alpha$ gives only liminf ≥ meas{G_α>λ} and limsup ≤ meas{G_α>λ/C}; the derivation now cites the locally uniform convergence $q_t\to G_\alpha$ on $[0,\infty)$ (from (3.22),(2.11) by dominated convergence) and the strict decrease of $G_\alpha$ (from (3.6)). Statement itself was already true (m4: numerically exact to ~1e-5).
11. **6th pass** (round 6, smy50njtl/m7, accepted 23:17 UTC): all 7 hunks re-verified OK; package CORRECTED-RIGHT. Filenames fixed at L633 (and in item 2): verify_fractional_caputo.py → source_verify_fractional_caputo.py, verification_output.txt → source_verification_output.txt. Minor notes not applied: L635 "≤5.3e−15" vs displayed 5.33e−15; retained word "weaker" at L592.
12. **8th pass** (round 7): L635 bound corrected to 5.4×10⁻¹⁵ (shipped max err 5.33×10⁻¹⁵); L592 drops the dangling word "weaker".

### GR-1 — accepted: smy4sv71j/m7, m4; smy4umdjq/m1; smy4uor0g/m1, m2, m8
1. Thm. 8 proof L640: a_0−2 = s−6 ≠ s−7; cubic term odd → vanishes; quartic gives O(M_4 R^{a_0−3}) = O(M_4 R^{s−7}).
2. Thm. 2, L200–206: c_{2,s} = 1/(2π(2−s)) + (ln2−γ_E)/(2π) + O(2−s); hence −2m c_{2,s}|x|^{s−2} = −m/(π(2−s)) + (m/π)ln|x| + (m/π)(γ_E−ln2) + O(2−s) — printed O(2−s) remainder false.
3. (6.2) scope: O(M_4 R^{s−7}) not uniform as R↓a (disk indicator: α_R→∞); R→∞ or R≥2a.
4. Prop. 5 L348–352: p=2 error order: |μ_−|=½u^{−3}+O(u^{−9/2}), μ_+=1−u^{−3}+O(u^{−6}).
5. Labels: L102 "(1.1c)", L323 "(3.9a)/(3.9b)" undefined; the collective (3.7) reference (harmless; the digest's old "L226" note was wrong); L268 "checked in Lemma 1"; L321 f overload. 6. L531 ψ_s normalisation. 7. script centre 5.38853 vs 5.401273 (no printed claim). 8. Thm 2(3) wording "no nonnegative decaying" — obstruction is decay (minor).
9. **3rd pass** (smy4uor0g/m4, accepted 22:10 UTC). Theorem 7 statement: "let $\psi_s$ solve (1.8) in $\mathcal S'(\mathbb R^2)$" did not pin $\psi_s$ down; now normalised by $\psi_s(x)\to0$ as $|x|\to\infty$, equivalently $\psi_s=-2c_{2,s}\int\kappa(y)|x-y|^{s-2}d^2y$ (the representative the proof uses via $\hat\psi_s=-2|k|^{-s}\hat\kappa$). Note: m4's justification that $\psi_s+|x|^2$ is "again a solution since $(-\Delta)^{s/2}|x|^2=0$" was not used — for $0<s<2$ the pairing $\int|x|^2(-\Delta)^{s/2}\varphi\,dx$ diverges at infinity in $\mathbb R^2$ ($|x|^2(-\Delta)^{s/2}\varphi\sim c|x|^{-s}$), so the operator is not defined on quadratics by the naive pairing and no such identity holds as an $\mathcal S'$-statement; what is unambiguous is the constant (and affine for $s>1$) ambiguity, which $\Delta$ annihilates, so (5.1)–(5.4) were in fact invariant under the kernel part. The normalisation makes the statement precise regardless. L321 f overload (cosmetic) not applied.
10. **6th pass** (round 6, smy50njtl/m7, accepted 23:17 UTC): (a) L350 (proof of Prop. 5, p=2 branch): the retained first line's remainder O(u^{−2q}) = O(u^{−6}) was false — u^6(μ_tot−1+u^{−3}/2) ~ −(5/4)u^{3/2} (witness −1.25e3 at u=1e2, −1.25e9 at u=1e6) — and contradicted the corrected L351; now O(u^{−9/2}). (b) filenames fixed: L692 verification.py → source_verification.py and verification_output.txt → source_verification_output.txt; L717 references.md → references_source.md. Verified OK: the other 7 hunks incl. the c_{2,s} constant, K_s, the quartic remainder and the Theorem 7 normalisation.
11. **8th pass** (round 7): L323 "first/second formula of (3.9)" (single tagged display); (3.11) L337 remainder harmonised to \(O(u^{-9/2})\).

### REL-4 — accepted: smy4sv71j/m7; smy4umdjq/m8; smy4uor0g/m1, m2, m8
1. Eq. (5.5) L419: +O(log s) false; log|Ê| = −|x|√(wτ^α/η)s^{(1+α)/2} − (|x|/2)√(wτ^α/η)τ^{−α}s^{(1−α)/2} + ((α−1)/2)log s + O(1); remainder Θ(s^{(1−α)/2}). Proof survives ((1/s)log|Ê|→0). (5.4) sharper: relative error ½τ^{−α}s^{−α}+O(s^{−2α}).
2. L270 "positive real part" fails at α=1, Re s=0. 3. L109 "see Remark 5.4" dangling. 4. α=1 domain convention (L181/258); L485 (6.4) citation; L472 convention k·U=s′. 5. Thm. 4.3 statement: add k∈ℝ\{0} explicitly (says only "k≠0"; complex k=i/2 gives positive roots (−1+√2)/2 shear, ≈0.3584 sound; §1.2 L80 has real k globally). 6. Packaging: verify.py/verify_output.txt cited instead of source_verify.py names (fixed in the 5th pass: source_verify.py / source_verification_output.txt / references_source.md at L22, L362, L539).
7. **5th pass** (round 6, smy50njtl/m1, accepted 23:05 UTC): (a) eq. (5.5) L420: the corrected remainder "+O(1)" was false for 0<α<1/3 — from √(1+x)=1+x/2−x²/8 the next term is +(|x|/8)√(wτ^α/η) τ^{−2α} s^{(1−3α)/2}; now displayed as +O(1)+O(s^{(1−3α)/2}) (witness α=0.2: residual grows like s^{0.2}/8). (b) α=1 domain convention (L181/258) recorded as an unapplied cosmetic leftover.

### DG-1 — accepted: smy4sv71j/m6, m7; smy4umdjq/m3; smy4uor0g/m1, m5, m8; smy4wdui0/m1
1. Lemma 2.2 L147/152: hypothesis "no first-order coupling out of the kernel" fails for metric perturbations: E e_0 = −½h_{θθ} = (m²/2)e^{imθ} ≠ 0 (h=e^{imθ}); only E_00=0; "automatic" false. Repair: (2.7) holds for entries with k,n≠0 by exact-zero-eigenvalue/resolvent argument (or arclength reduction); no formula change.
2. Complex h intermediate device is not symmetric (bookkeeping for real perturbations).
3. Thm. 4.1 endpoint: regular on [0,T_α), continuous to T_α; (4.3) 0/0 at T_α.
4. L365 typo e_{im}→e^{imθ}. 5. Minor: L315–320 projection vs normal O(ε²); L332 "equivalently".
6. **7th pass** (round 6, smy50njtl/m4, accepted 23:22 UTC): DG-1 hunk 1 (the pass-1 repair at L147/L152) was itself faulty: (a) "0 remains an exact eigenvalue of L_0+εE" is false for the real metric perturbation h=cos mθ — with E_{±m,0}=m²/4, E_00=0, second-order perturbation theory gives λ_0(L_0+εE)=ε²m²/8+O(ε³)>0; only the actual family \widetildeΔ_{w_ε} has the exact zero eigenvalue w_ε^{1/2} (for complex bookkeeping h the linear family does have an ℓ² zero mode for |ε|<1/2); (b) "the only entries of (2.7) used below" with k,n≠0 is false, q_α(0,1)=−1 is used at L403 (m=1); (c) the L147 clause "preserves the zero eigenspace …" is not met by metric perturbations, contradicting L152; (d) Ee_0=−½h_{θθ}≠0 needs m≠0. Rewritten: hypothesis now E_00=0 (with the actual family's exact zero eigenvalue noted); L152 states Ee_0=m²/2·e^{imθ}≠0 for h=e^{imθ}, m≠0, that f(0)=0 and E_00=0 suffice, that q_α(0,1)=−1 is used, and the complex-h zero mode. Filenames: L17, L559 verify.py→source_verify.py, verification_output.txt→source_verification_output.txt. DG-1 2/3 hunks OK (hunks 2 and 3 verified).
7. **8th pass** (round 7): L147 adds the hypothesis \(L_0+\varepsilon E\le0\) for small \(|\varepsilon|\) (with the actual family's exact zero eigenvalue noted); L152 "used below, the zero eigenvalue…" comma and "the first-order perturbation \(E\)"; L164 \(|n|^{2\alpha-2}\) (was \(n^{2\alpha-2}\)); L472 "Negativity in (5.10)".

### DG-2 — accepted: smy4sv71j/m6; smy4umdjq/m3; smy4uor0g/m1, m2, m5, m8; smy4wdui0/m1
1. Cor. 5.2 L528 final sentence → table: β<α both→0; β=α flat→c_F≠0, curved→0; α<β<α+1 flat diverges, curved→0; β=α+1 flat r^{−1}, curved→c_CB≠0; β>α+1 both diverge. Thm 5.1 + first sentence correct.
2. Thm 3.2 L209–215: Laplace transform needs u of exponential order (Gronwall) and u≠0.
3. Thm 3.4 L248/252: "λ≠0" vs "real-analytic in λ near 0". 4. Prop 3.6 L327: XY≠YX unused.
5. §1.2 L64: "AC on compact subintervals of (0,T]" insufficient for Caputo integral. 6. L325 "(3.13)" → item-3 display (line 305). 7. Minor: L151 ±∞; L103 V_1 notation; Prop 6.2 sketch; packaging.
8. **7th pass** (round 6, smy50njtl/m4, accepted 23:22 UTC): DG-2 5/5 hunks OK, CORRECTED-RIGHT (re-derived: weighted integrability witness f=s sin(1/s), Gronwall exponential order, (3.9), (3.14), Cor 5.2 case table). Filenames fixed: L17 references.md→references_source.md; L569 verification.py→source_verification.py, verification_output.txt→source_verification_output.txt.

### RH-2 — accepted: smy4sv71j/m7, m4; smy4umdjq/m7; smy4uor0g/m1, m2, m7, m8
1. §7 L815: "≈10^{−7} or better" → max |err| 3.56e−7 (1.83e−7, 3.56e−7, 9.37e−8).
2. L701: ψ' = −¼t^{−3/2} + O(t^{−2}) — O(t^{−2}) dominates the main term; correct to O(t^N) (all N) / o(t^{−3/2}).
3. L752: zeros of G_α "only for complex s" → within 0<Re s<2; real zeros at s=2(1+α+k)>2.
4. L538 biconditional wording (RHS unconditionally false ⇒ ≡ ¬RH). 5. L803, L783 minor.
6. **4th pass** (smy4uor0g/m7, accepted 22:30 UTC): verdict on the current files VERIFIED — no counterexample, ~40 independent checks (forced zero s_0=2(1−θ) for α∈{2/3,0.3,0.8,5/3,2.4,0.5}; B_2(2)=2/π≠0; (4.2) by direct quadrature with the boundary term included; k=0,±1,±2 zeros of Γ(s)(1+A2^{−s}) to 1.3e−24; (2.1)/(2.2) to 22 digits; Lemma 2.2 continuation at z=−1 to 8.5e−10; (3.3) to 4e−7…1e−10). Two literal caveats applied: Lemma 3.1's "In particular … exactly −α<Re z<1−α" now reads "with $c_0\ne0$ and $c_\infty\ne0$"; §4.4 "A finite linear combination can only add spurious zeros" → "with $A_c\not\equiv0$ … (if $A_c\equiv0$ then $\mathcal G\equiv0$ identically)". Its two remaining remarks are non-edits: Lemma 2.1's moment (2.7) is proved from Lemma 2.2 (later in the text, but acyclic), and §6.2–6.3 are qualitative remarks.
Note: prior report's "citation swap" is wrong — L185 correctly cites (2.9) for φ, (2.8) for ψ.
7. **Prior-report note (re-checked by smy4uor0g/m7, 4th pass):** the earlier RH-2 `verification_report.md` missed the L538 logical slip, the §5.2 flatness remark and the §6.1 real-zero refinement (it quotes the conclusions without comment); its positive claims (identities (2.1)–(6.7), forced zero, integer case, α=1/2 threshold) were re-derived and confirmed.
8. **5th pass** (round 6, smy50njtl/m2, accepted 23:00 UTC): all six hunks re-verified OK; packaged-file-name fixes: L815 `verify.py`→`source_verify.py`, L823 `verification_output.txt`→`source_verification_output.txt`, L858 `references.md`→`references_source.md`.
Lean: RH2_core.lean — 10 theorems (Gamma product/cancellation, forced-zero arithmetic/location, A_α nonvanishing); axioms [propext, Classical.choice, Quot.sound].

### RH-3 (coupled, m7 + m3) — accepted: smy4sv71j/m4, m7; smy4umdjq/m2; smy4uor0g/m1, m3, m8
m3: L81 bottom/top swapped (s=1/2+iz: x−iR↦c_++ix, x+iR↦c_−+ix) and "contains all zeros … except |Re z_ρ|>T" wording; L368 fixed |v|≤3/5 strip → 1/2+r_0<a; L558 "logarithmically" → (2/3)log³K; L343 "entire extension"; L29 circular Slobodeckij wording; L347 comparison series; L328 subspace step; L100 termwise shift; L535 "necessary"; L247 "exactly" scope; L472–477 shell; packaging.
m7: L424 Cor. 7 cutoff split; L289 homogeneity (δ^{(k)} degree −(k+1)); L608 §4.3 heading; Cor. 4 (1−χ)u step; L397–403 1/conj(s−ρ₀); Prop. 9 domain sentence, endpoint lower bound; L505 I wording; L583 β_0; L446 Re s>1/2 includes pole line; L109 monotone convergence; L105 wording; packaging.
2nd pass (smy4wdui0/m3): m3 proof of Thm 1.1, termwise display was missing the factor n^{−1/2} (the display now reads (2π√n)^{−1}ĥ(log n); checked numerically with h=e^{−z²}, n=2: line integral 0.1768949957 = ĥ(log 2)/(2π√2)).
5th pass (round 6, smy50njtl/m3, accepted 23:08 UTC): m7 Cor. 10 L504 "I around γ"→"around 0"; m7 Cor. 7 proof L424–426 χ→χ₁ in the two sentences and display after the split; m7 §4.3 L582 β₀ wording rewritten; filenames fixed in m3 (L572, L591) and m7 (L613, L643). Not applied: m3 §0 item 1 L45 "exactly for s>1/2" (see leftovers).
8th pass (round 7): m3 §0 item 1 L45 now reads "canonical continuous extension … for $s>1/2$ … on supports with $L>\log 2$ (Theorem 2.3(2))", so the "exactly" overstatement is repaired.

### REL-3 — accepted: smy4sv71j/m1; smy4umdjq/m4; smy4uor0g/m1, m2, m7, m8
1. L758 (7.8): τ_c^{1−α} → τ_c^{α−1} (s^{α−1}z^{1−α}=τ_c^{α−1}, z=s/τ_c).
2. L1020 §9 table: γ_p^{−1/α} → γ_p^{−α} (per (8.19)).
3. L193: cosmetic forward reference to Lemma 2.2 (L195).
4. L377 (Thm 3.1(iii) proof): s↦f₀(x₀+(p/m)s,p) is not defined (argument leaves Σ_{n,a}); the constant-in-s form gives it directly; drop the Caputo product-rule clause.
5. L812 (Cor 7.3 proof): "argument in a compact subset of (0,∞)" fails as p⁰→∞ (argument→0, φ'_α∼z^{α−1}); bound |φ'_α(z)|≤Cz^{α−1} fixes domination.
6. L818 (Cor 7.4 proof): "N^i=0" needs a lab-isotropic equilibrium; x-independence alone suffices.
7. Tag jump (8.16)→(8.18), no (8.17).
8. L134 (Remark 1.2): Weil–Marchaud missing 1/Γ(1−α) factor (descriptive).
9. L1041: "symbolic" checks claimed but the script is numeric only; it hard-codes τ_c=1 (blind to the (7.8) τ power).
10. **2nd pass** (statement-level adversarial follow-up `smy4wdui0/m3`, accepted 21:55 UTC):
    (a) abstract item 5 gains the event condition of Cor. 7.2 (p↦h₀(x₀(x,p),p) strictly positive on a positive-measure momentum set); the numbered Cor. 7.2 was already correct and h₀≥0 is sharp (dropping it to f₀≥0 allows ∂_μN^μ>0, witness h₀=−0.99f_eq on [1,1.9), +0.01 on [1.9,2], α=1/2, t=0.7: ∂_μN^μ=+0.0258).
    (b) Remark 3.2 (3.10): the absolute O(t^{−2α}) needs f₀(·,p) bounded along the characteristic; without it the remainder is only O(t^{−2α})[f₀(0,x−v_p t,p)−f_eq(p)] (witness f₀(0,y,p)=e^{|y|}, α=1/2, p⁰=2).
    (c) Thm 4.1: statement now transforms the equilibrium profile as well, f_eq′(p′)=f_eq(Λ⁻¹p′) (the proof already did; fixed f_eq is false for non-invariant f_eq, witness f_eq=p⁰, β=0.6).
    (d) Prop 8.3(i): "at every event with a>0" is false pointwise — the residual tends to τ_c^{−α}h̃|_{t′=0}≠0 as t′↓0, so the equation fails on a right neighbourhood of t′=0 but can hold at an isolated t′>0 (witness α=1/2, β=0.8, v_{p′}=0.9, a=0.1: residual = +0.394 at t′=0.01, 0 at t*=0.1859911413, −0.046 at t′=1; reproduced independently).
    (e) Remark 8.4 (8.19): ratio needs h₀(p)≠0.
11. **Prior-report note (re-checked by smy4uor0g/m7, 4th pass):** the earlier REL-3 `verification_report.md` is stale — its three claimed corrections do not apply — and it missed the (7.8) τ_c power slip (it reproduces τ_c^{1−α} as if correct), the §9-table γ_p entry, the Remark 1.2 normalisation and the abstract's event condition; all four were re-checked independently and confirmed here.
12. **8th pass** (round 7): L1057 `references.md` → `references_source.md`.
