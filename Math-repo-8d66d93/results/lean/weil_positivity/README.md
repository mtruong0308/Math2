# Weil positivity (Task B of the KK deep dive): Lean files accepted from swarm `smxv44sf4`

Four reports were accepted after recompilation and statement review (Lean 4.33.1,
`import Mathlib` only): m5 (zero structure), m1 (multiplicity), m4 (audit + 16-mode
Legendre certificate) and m6 (test-function analytic core + explicit formula as a named
hypothesis). They formalise the *analytic zero-side* part of
`results/kk-weil-explicit-formula.md` §4 — definition (4.1), the easy direction (4.2) of
Theorem 4.3, and the criterion with the converse isolated as a named hypothesis — plus a
conditional derivation of the prime-only form (4.7). The explicit formula (3.1)/(3.2),
convergence of the zero sum and Weil's converse are named hypotheses, not theorems.  (The
archimedean identity (4.3) was proved unconditionally afterwards, by five independent
proofs in `unconditional/`, swarm `smxv6hr2s` — see “Five independent accepted proofs”
below.  The contour round `smxv8777k` is folded in `contour/`: `MellinPerron` is proved
unconditionally, `BallStripAgreement` follows from `ZeroCountingBound`, and the false
`CritLineIntegrable` is reworked into the principal-value form `ContourShiftReal` and the
multiplicity-aware `ContourShiftMult` — see the last section.)

| file | member / direction | contents |
|---|---|---|
| `weil_explicit_formula.lean` (1238 lines, namespace `WeilEF`) | m6 / d2 | the **corrected C^∞ test-function core**: `EvenRealTest` (`ContDiff ℝ ∞`, compact support, even), `fhat`/`Phi`, `Phi_eq_fhat`, `Phi_conj`, `Phi_one_sub`, `Phi_one_eq_Phi_zero`, `Phi_critical_line`, `Phi_differentiable` (entire), `Phi_convSelf : Phi (f*f) s = (Phi f s)^2`, `NontrivialZero` + `conj` + `one_sub` (`riemannZeta_neg_odd_ne_zero`), `zeroSet`/`Qtrunc`, under `RiemannHypothesis` the square form `Phi_sq_eq_of_RH`, positivity/reality/monotonicity and the pairing `Qtrunc_pairing_of_RH` = 2 Σ_{γ>0} F(γ)² + [1/2 ∈ zeroSet T] F(0)²; `WeilSum`, `WeilPositivity`, `WeilQ`, `WeilConvergence`, `weil_criterion_mp`, `WeilConverse`; named hypotheses `ExplicitFormula31`/`ExplicitFormula` (`explicitFormula31_iff`), `ArchimedeanIdentity` (4.3); `weilQ_eq_geometric` derives (4.7); `weil_criterion_geometric` (RH ↔ prime-side positivity under the four hypotheses); `weilPositivityQ_iff_geometric`, `geometricSide_nonneg_of_RH`, `summable_primeSum` |
| `zero_structure.lean` (563 lines, namespace `ZetaZeroStructure`) | m5 / d4 | zero structure of `riemannZeta`: `zeta_eq_zero_imp_trivial_or_strip`, `trivial_zero_iff`, `nontrivialZero_iff` (the note's `NontrivialZero` is exactly the zeros with `0 < Re s < 1`), symmetries `ρ ↦ 1 − ρ` and `ρ ↦ conj ρ`, RH consequences, `zerosInStrip` and `finite_nontrivialZeros_im_le` (the note's `|γ| ≤ T` cutoff is finite), `zerosInBall_filter_eq_zerosInStrip` under RH |
| `weil_positivity_mult.lean` (985 lines, namespace `WeilPositivity`) | m1 / d1 | multiplicity-weighted $Q$: `zetaZeroMult ρ = analyticOrderNatAt riemannZeta ρ`, `zetaZeroMult_spec`, `meromorphicOrderAt`/divisor agreement, `zetaZeroMult_conj`, `zerosWithMult`/`QmultTrunc`/`QmultTrunc_eq_sum`, under `RiemannHypothesis` `re_QmultTrunc_nonneg_of_RH`, `im_QmultTrunc_eq_zero_of_RH`, `QmultTrunc_re_mono_of_RH`, `Qtrunc_re_le_QmultTrunc_re_of_RH`, `QmultTrunc_re_eq_pairing_of_RH`; `WeilMultSum`, `WeilMultPositivity`, `WeilMultQ`, `weil_mult_criterion_mp`; `WeilMultConverse`/`WeilMultConvergence` unproved |
| `Snapshot.lean` (391 lines, namespace `WeilPositivity`) | m1 (earlier swarm `smxuwhn05`) | the distinct-zero snapshot audited by `Audit.lean` |
| `Audit.lean` (341 lines, namespace `WeilAudit`) | m4 / d3 | audit lemmas on the snapshot: pole identities `fhat_I_div_two_eq_Phi_zero`, `Phi_one_eq_fhat_neg_I_div_two`, `fhat_I_div_two_eq_fhat_neg_I_div_two`; `NontrivialZero.conj`, conjugation pairing, `Qtrunc_eq_pair_of_RH`, `Qstrip_eq_Qtrunc_of_RH` (strip `|Im ρ| ≤ T` ↔ ball `√(T²+1/4)` under RH), `weighted_Qtrunc_re_nonneg_of_RH`, `WeilConvergenceC` + `weilConvergenceC_iff_of_RH`, `WeilQ_eq_zero_of_no_limit` |
| `Legendre16.lean` (286 lines, namespace `WeilFinite16`) | m4 / d3 | 16-mode Legendre certificate: `abs_quad_sub_le`, `bound_conjTranspose_mul_self_add`, `posDef_of_entrywise_close`; rational `B05`/`B08 = LᴴL + c·1` with `B05_posDef`, `B08_posDef`; conditional `legendre16_L05_posDef_of_entrywise_bound` (Hermitian 16×16 A with `|A_ij − B05_ij| ≤ 10^{-11}` is PosDef) and the `L = 0.8` analogue (`10^{-19}`) |
| `*_REPORT.md` | | the members' reports (statement-by-statement mapping, axiom outputs, limitations) |
| `legendre16/` | m4 | external 100-digit check `verify_legendre16.py` (+ `cert_*.txt`, `matrices_*.pkl`, generators, output); `PASS` |

## Correction applied by the judge (20 Dec 2026)

As submitted, `EvenRealTest` in `Snapshot.lean`, `weil_positivity_mult.lean` (and the
copies in m4's directory) used `ContDiff ℝ ⊤ f`.  In current Mathlib
`ContDiff` takes `n : ℕ∞ω = WithTop ℕ∞`, where `⊤ = ω` is **analytic** and
`∞ = ((⊤ : ℕ∞) : ℕ∞ω)` is C^∞ — so that class consists only of `f = 0`
(compactly supported analytic).  m6's `weil_explicit_formula.lean` flagged this and uses
`ContDiff ℝ ∞ f` from the start.  The same one-line change
(`ContDiff ℝ ⊤ f` → `ContDiff ℝ ∞ f`, plus `open scoped ContDiff`) was applied to
`Snapshot.lean` and `weil_positivity_mult.lean`; both recompile with the same axiom
counts (18 and 61 lines) and `Audit.lean` (18 lines) compiles against the patched
snapshot.  No statement or proof was otherwise changed.

## Half-line form (3.7) — m5, swarm `smxv585ng` (`halfline/`)

`halfline/HalfLine.lean` (703 lines, namespace `WeilHalf`, imports a copy
`WeilExplicitFormula.lean` of the base file) proves the reflection algebra
(`Lphi`, `reflectTest`, `Phi_reflectTest`, `archX_reflectTest`, `primeSumGen_reflectTest`,
`sum_symm_one_sub`) and the implication

* `halfLine_form : WeilEF.ExplicitFormula31 → ArchimedeanIdentityGen → (3.7)` for every
  `φ ∈ C_c^∞(0,∞)`: `(1/2) Σ_{ρ∈zeroSet T}(Lφ(ρ)+Lφ(1−ρ)) → Lφ(1) − ∫_0^∞ φ(x)/(e^{2x}−1) dx − Σ_n Λ(n) φ(log n)`
  (with `halfLine_form'`, `halfLine_form_of_explicitFormula`);
* converse `explicitFormula31_of_halfLine_vanishing` on even `g` vanishing near 0;
* `ArchimedeanIdentityGen` (the general even C^∞ form of (4.3)) is implied by the note's
  exact (4.3) hypotheses (`ArchimedeanIdentityNote`) and implies `WeilEF.ArchimedeanIdentity`.

`halfline/Axioms.lean` (18 `#print axioms` lines), `Statements.lean`, `REPORT.md`.
Build: `cd results/lean/weil_positivity/halfline && LEAN_PATH="$PWD:$LEAN_PATH" lean -o WeilExplicitFormula.olean WeilExplicitFormula.lean && LEAN_PATH="$PWD:$LEAN_PATH" lean HalfLine.lean`.

## Build

    lean zero_structure.lean
    lean weil_positivity_mult.lean
    lean Legendre16.lean
    lean weil_explicit_formula.lean
    lean -o Snapshot.olean Snapshot.lean
    LEAN_PATH="$PWD:$LEAN_PATH" lean Audit.lean          # imports Snapshot
    (cd legendre16 && python3 verify_legendre16.py)     # PASS, ~0.1 s

Axioms: every `#print axioms` line is `[propext, Classical.choice, Quot.sound]`
(the `open Classical` files print `choice`); no `sorry`, `admit`, `native_decide` or
`axiom`.  Accepted by the judge after recompiling copies in `.scratch/verify_w_m5/`,
`.scratch/verify_w_m1/`, `.scratch/verify_w_m4/`, `.scratch/verify_w_m6/` and the
patched tree in `.scratch/verify_results_wp2/`.

## The explicit-formula round (swarm `smxv585ng`) — `leftovers/`

One submission was accepted: m5's half-line form (3.7), `halfline/HalfLine.lean` (above).
The other four members ended without a submission; their compiling files are recorded
under `leftovers/` (see `leftovers/README.md`): m3 `WeilArchimedeanIdentity.lean`
(`WeilArch.archimedeanIdentity_from_gauss : GaussDigamma → WeilEF.ArchimedeanIdentity`),
m4 `Contour.lean` ((3.5) unconditional, (3.6) under integrability,
`explicitFormula31_of_hypotheses`), m1 `WeilZeroConv.lean` + `ZeroCounting.lean`
(`weilConvergence_of_zeroCounting : ZeroCountingBound → WeilEF.WeilConvergence`), m6
`GaussianWeil.lean` (Gaussian special case).  They are not accepted submissions.

## The Gauss-digamma round (swarm `smxv6hr2s`) — `unconditional/`

Accepted submission (m6, direction d4): `unconditional/WeilArchimedeanIdentityUnconditional.lean`
(3110 lines, `import Mathlib` only; lines 1–2503 are a verbatim copy of
`leftovers/m3_archimedean/WeilArchimedeanIdentity.lean`) proves **Gauss's digamma
representation** and hence makes the archimedean identity (4.3) unconditional:

* `GaussProof.digamma_eq_integral : 0 < s.re → digamma s = −γ + ∫_x∈(0,1) (1 − x^{s−1})/(1 − x)`
  (from the Beta integral $B(s,t)=\Gamma(s)\Gamma(t)/\Gamma(s+t)$ as $t\to0^+$);
* `GaussProof.digamma_re_eq_integral`, `integral_one_sub_cpow_eq_Arch.archK` (the substitution $x=e^{-2u}$);
* `WeilArch.gaussDigamma : WeilArch.GaussDigamma`, `WeilArch.archGaussDigammaIntegral : Arch.GaussDigammaIntegral`;
* `WeilArch.archimedeanIdentity : WeilEF.ArchimedeanIdentity` (4.3) — no hypothesis;
  `WeilArch.archimedeanIdentity_general_unconditional` for every `EvenRealTest g`
  supported in `[-2L, 2L]`;
* `WeilArch.weilQ_eq_geometric_unconditional`, `WeilArch.weil_criterion_geometric_unconditional`
  (only `ExplicitFormula`, `WeilConvergence`, `WeilConverse` remain as hypotheses).

`unconditional/GaussDigammaProof.lean` (568 lines, namespace `GaussProof`) is a
self-contained proof of the same representation.  `unconditional/REPORT.md` has the full
list.  Rebuild: `cd unconditional && lean GaussDigammaProof.lean && lean WeilArchimedeanIdentityUnconditional.lean`
(6 s and 13 s; axioms `[propext, Classical.choice, Quot.sound]`; no `sorry`).

### Five independent accepted proofs (m6, m4, m5, m3, m1)

The same statement `WeilArch.GaussDigamma` was proved five times, by independent routes:

* `unconditional/WeilArchimedeanIdentityUnconditional.lean` + `GaussDigammaProof.lean`
  (m6, Beta-integral route) — see above;
* `unconditional/m4/GaussDigammaUnconditional.lean` (standalone; and `Gauss.lean` +
  `Base.lean`): `WeilArch.gaussDigamma_proved : WeilArch.GaussDigamma`,
  `archimedeanIdentity_unconditional : WeilEF.ArchimedeanIdentity`;
* `unconditional/m5/GaussDigammaProof.lean` (standalone; and `Proof.lean` + `Base.lean`,
  Bohr–Mollerup / log-convexity route): `GaussProof.gaussDigamma_unconditional :
  WeilArch.GaussDigamma`, `GaussProof.archimedeanIdentity_unconditional`.

All compile exit 0, no `sorry`, axioms `[propext, Classical.choice, Quot.sound]`.

A fourth proof (m3, Beta-pole route) is `unconditional/m3/GaussBeta.lean` (552 lines,
standalone: `GaussBeta.gauss_digamma_complex`, `gaussDigamma_real`, `gaussDigamma_holds`),
with `GaussDigamma.lean` / `GaussDigammaGaussian.lean` the assemblies against the target
file: `WeilArch.gaussDigamma_holds : WeilArch.GaussDigamma`,
`WeilArch.archimedeanIdentity_holds : WeilEF.ArchimedeanIdentity`.

A fifth proof (m1, convexity route) is `unconditional/m1/GaussDigammaConvex.lean`
(1019 lines, standalone: `GaussConvex.complex_gauss_identity`, `GaussConvex.Fr_eq`,
`GaussConvex.gaussDigamma`), with `unconditional/m1/WeilArchimedeanIdentityUnconditional.lean`
(target copy + proof + wrappers: `WeilArch.gaussDigamma`,
`WeilArch.archimedeanIdentity : WeilEF.ArchimedeanIdentity`,
`WeilArch.archimedeanIdentity_general_unconditional`,
`WeilArch.weilQ_eq_geometric_unconditional`, `WeilArch.weil_criterion_geometric_unconditional`).
`unconditional/m1/REPORT.md` also records m1's independent audit of the m6 and m5 files.

## The contour round (swarm `smxv8777k`) — `contour/`

Folded 20 December 2026.  `contour/MellinPerron.lean` (m7, accepted) proves
`WeilMP.mellinPerron : WeilContour.MellinPerron` unconditionally — the truncated
Mellin–Perron identity (3.3).  `contour/BallStripAgreement.lean` (m4) proves
`WeilBallStrip.ballStripAgreement_of_zeroCounting : ZeroCountingBound → BallStripAgreement`.

The literal `WeilContour.CritLineIntegrable` is false if ζ has a critical-line zero
(`contour/CritLineDefect.lean`: `WeilAudit.critLineIntegrable_imp_no_critical_zero`,
`WeilAudit.not_integrable_critLine_of_critical_zero`,
`WeilAudit.critLinePartial_eq_zero_of_critical_zero`).  It is replaced by:

* the real-part principal-value form: `WeilCritLineRe.critLineRePartial`,
  `WeilCritLineRe.tendsto_two_mul_critLineRePartial` (unconditional real-part (3.6)),
  `WeilCritLineRe.ContourShiftReal`, and
  `WeilCritLineRe.explicitFormula31_of_zeroCounting_contourReal : ZeroCountingBound →
  ContourShiftReal → ExplicitFormula31` (with `MellinPerron` and `BallStripAgreement`
  discharged), `WeilCritLineRe.explicitFormula_of_zeroCounting_contourReal`;
* the multiplicity-aware form: `WeilCritLineRe.SimpleNontrivialZeros`,
  `WeilCritLineRe.zeroMult`, `WeilCritLineRe.ContourShiftMult`,
  `WeilCritLineRe.explicitFormula31_of_zeroCounting_contourMult_simple : ZeroCountingBound →
  SimpleNontrivialZeros → ContourShiftMult → ExplicitFormula31`, plus
  `MultZeroCountingBound` / `BallStripAgreementMult` and their reductions.

**Target A (m6), folded 20 December 2026**: `TargetA.zeroCountingBound :
WeilZeroConv.ZeroCountingBound` (`contour/TargetA.lean`), with `TargetA.weilConvergence :
WeilEF.WeilConvergence` and the multiplicity-weighted `TargetA.exists_multiplicity_zeroCountingBound`;
the analytic inputs are in `ZeroStructure.lean`, `XiBasic.lean`, `GrowthTest.lean`,
`TopInt.lean`, `LambdaBound.lean`, `XiGrowth.lean` (circle growth
`XiGrowth.exists_xi_bound`).  `contour/FinalAssembly.lean` assembles it with the
corrected reduction:
`WeilCritLineRe.zeroCountingBound_unconditional`, `weilConvergence_unconditional`,
`ballStripAgreement_unconditional`, `multZeroCountingBound_unconditional`,
`ballStripAgreementMult_unconditional`,
`explicitFormula31_of_contourReal : ContourShiftReal → WeilEF.ExplicitFormula31`,
`explicitFormula31_of_contourMult_simple : SimpleNontrivialZeros → ContourShiftMult →
WeilEF.ExplicitFormula31`, and the `ExplicitFormula` versions.

Remaining named hypothesis: `WeilCritLineRe.ContourShiftReal` (or
`SimpleNontrivialZeros` + `ContourShiftMult`) for the literal distinct-zero
`ExplicitFormula31`; for the multiplicity-corrected `ExplicitFormula31Mult` it is
`ContourShiftMult` alone, since the multiplicity-weighted zero counting is unconditional
(`WeilMultZC.multZeroCountingBound`, `TargetA.exists_multiplicity_zeroCountingBound`).

Six reports of the swarm were accepted by the judge and are copied verbatim under
`contour/m1/`, `contour/m3/`, `contour/m4/`, `contour/m6/`, `contour/m8/` (plus m7 at
top level): m7 `MellinPerron`; m4 the reworked `CritLineIntegrable`, `ExplicitFormula31Mult`
(`CorrectedReductionMult.lean`); m3 the defect/simplicity audit and
`WeilMultZC.multZeroCountingBound`; m8 the symmetric principal-value route
(`CritLinePV`, `explicitFormula31_of_hypotheses'`); m1 an independent Target A proof
(`ZC.zeroCountingBound`) and `ZC.explicitFormula31Mult_of_contourShiftMult`; m6 Target A
and zero-sum convergence (`TargetA.exists_tendsto_zeroSum`,
`exists_tendsto_multiplicity_zeroSum`).  See `contour/README.md` and `contour/Check.lean`.

### Leftover drafts under `contour/m2/` and `contour/m5/` (not accepted)

* `contour/m5/` — m5's compiling Hadamard/Weil-1952 chain (13 files):
  `WeilHadamard.explicitFormula31_of_hadamard : HadamardIntegralIdentity →
  MellinPerronAt2 → ArchimedeanRe2Limit → AllNontrivialZerosSimple →
  ZeroCountingBound → WeilEF.ExplicitFormula31` (`MainTheorem.lean`), a conditional
  reduction.  See `contour/m5/NOTE.md`.
* `contour/m2/` — the compiling helpers `RectResidue.lean` (rectangular residue theorem
  `RectTest.rectBoundary_eq_sum_residues`), `ZetaLocal.lean`, `Exp.lean`,
  `TestRect.lean`; m2's main `ContourShift.lean` does not compile as-is and is not
  folded.  See `contour/m2/NOTE.md`.

### Second round on `ContourShiftReal` (swarm `smxva4tu4`) — accepted: m3 (d2), m1 (d7), m6 (d6), m4 (d5), m7 (d8), m2 (d4), m5 (d3)

Folded verbatim under `contour/smxva4tu4/m3/`.  Equivalence/obstruction results:
`contourShiftReal_iff_explicitFormula31`, `contourShiftMult_iff_explicitFormula31Mult`,
`contourShiftReal_iff_at_two`, `contourShiftMult_iff_at_two`, the defect identity
`contourDefectMult = contourDefectReal + stripMultDefect`,
`stripMultDefectVanishes_iff_simple_of_RH`,
`contourShiftReal_iff_simpleNontrivialZeros_of_contourMult_of_RH`,
`not_contourShiftReal_of_multipleZero_of_RH`, and
`sum_strip_weighted_of_one_sub_invariant`.  The single remaining analytic input is
`ContourShiftMult` (≡ `ExplicitFormula31Mult`); literal `ContourShiftReal` needs
`SimpleNontrivialZeros`.

#### m1 (d7) — vertical-line invariance (`contour/smxva4tu4/m1/`)

`WeilCritLineDV.lineIntegralTrunc_sub_eq_integral`,
`norm_lineIntegralTrunc_sub_le_const` (bound `B·Cg·(c2−c1)/(π(1+T²))`),
`hasDerivAt_lineIntegralTrunc`, `contourShiftMult_iff_at_two`, `contourShiftReal_iff_at_two`,
`contourShiftMult_iff_zeroSum`, `contourShiftReal_iff_zeroSum`,
`explicitFormula31_of_at_two_mult_simple`, `explicitFormula31_of_at_two_real`,
`exists_norm_logDeriv_riemannZeta_le`.

#### m6 (d6) — exceptional-height reduction (`contour/smxva4tu4/m6/`)

`WeilHeight.ExceptionalHeight`, `exists_good_height_near`,
`continuous_lineIntegralTrunc`, `continuous_critLineRePartial`, Lipschitz increments,
zero-sum increments, `tendsto_jumpMult`, `tendsto_jumpReal`,
`tendsto_zero_of_generic_bound`, `contourShiftMult_iff_generic`,
`contourShiftReal_iff_generic`, `explicitFormula31_of_generic_mult_simple`,
`explicitFormula31_of_generic_real`.

#### m4 (d5) — Fourier/Dirichlet side (`contour/smxva4tu4/m4/`)

`contourShiftMult_iff_explicitFormula31Mult`, `contourShiftReal_iff_explicitFormula31`,
`exists_tendsto_contourErrorMult`, `summable_zeroMult_Phi`,
`contourShiftMult_iff_tsum_value`, `contourShiftReal_iff_tsum_value`,
`exists_Phi_decay_strip_pow`, `tendsto_horizontal_of_poly_bound_gen`,
`horizontalEdgeVanishing_of_poly_bound`, `HorizontalEdgeVanishing`.

#### m7 (d8) — reflection symmetry / real structure (`contour/smxva4tu4/m7/`)

`lineIntegralTrunc_conj`, `lineIntegralTrunc_im_eq_zero`,
`analyticOrderNatAt_riemannZeta_conj`, `summable_zero_Phi_mult`,
`contourShiftReal_iff_zeroTsum_eq`, `contourShiftMult_iff_zeroTsumMult_eq`,
`ZeroSumValueIdentity ↔ ContourShiftReal`, `tsum_reflection_pair`,
`contourShiftReal_iff_halfPlane`, `contourShiftReal_iff_weightedTsum`.

#### m2 (d4) — PV bridge / critical-line interpolation (`contour/smxva4tu4/m2/`)

`critLineRePartial_cast_eq_critLinePV`, `contourShiftReal_iff_contourShiftStripPV`,
`HorizontalGrowthBoundStrip`, `criticalLineBoundaryLimit_proved`,
`contourShiftMult_of_horizontalGrowthBoundStrip : HorizontalGrowthBoundStrip → ContourShiftMult`,
`explicitFormula31Mult_of_horizontalGrowthBoundStrip`,
`contourShiftReal_of_horizontalGrowthBoundStrip_and_simple`.

#### m5 (d3) — Hadamard / Weil-1952 route (`contour/smxva4tu4/m5/`)

`WeilHadamard.archimedeanRe2Limit`, `summable_zeroMult_Phi`,
`explicitFormula31Mult_of_hadamard`, `contourShiftMult_of_hadamard`,
`contourShiftReal_of_hadamard_simple`, `hadamardIntegralIdentity_iff_explicitFormula31Mult`,
`contourShiftMult_iff_hadamardIntegralIdentity`.

### Leftover draft from the second round: `contour/smxva4tu4/m8/` (not accepted)

m8 (d1) ended without a submission; its compiling draft is folded as a leftover:
`WeilCSM.HorizontalGrowthHalf` (‖ζ'/ζ(σ ± iT)‖ ≤ C T^A, A < 2, on 1/2 ≤ σ ≤ c),
`contourShiftMult_of_horizontalGrowthBound`, `explicitFormula31Mult_of_horizontalGrowthBound`,
`contourShiftReal_of_horizontalGrowthBound_simple`,
`explicitFormula31_of_horizontalGrowthBound_simple`, `contour_identity_half`,
`tendsto_lineIntegralTrunc_half`, `tendsto_horizontal_half`.

## Weil's converse round (swarm `smxvn3519`) — `converse/`

Five submissions were accepted (m8 d2 audit, m7 d3, m4 d4, m6 d5, m3 d8) and folded
under `converse/smxvn3519/`.  All are reductions of `WeilEF.WeilConverse` to an explicit
Paley–Wiener peak hypothesis (the classical input of Weil 1952); `WeilConverse` itself is
not proved.  See `converse/README.md` for statements, files and caveats.
