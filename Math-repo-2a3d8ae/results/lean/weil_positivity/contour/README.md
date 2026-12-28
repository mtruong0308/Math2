# The contour and zero-counting round (swarm `smxv8777k`) — `contour/`

Folded 20 December 2026 from `.ultramath/smxv8777k/` (m7 direction d3, accepted by the
judge; m4's `BallStripAgreement` d2 and `ContourShiftReal` d9; m3's audit d8; m6's
Target A chain, re-verified here).  Every file compiles with `lean File.lean` (exit 0),
contains no `sorry`, `admit`, `native_decide` or `axiom`, and every `#print axioms` line
is contained in `[propext, Classical.choice, Quot.sound]` (`Check.lean` collects the
checks).

## What is discharged

* **Target A**: `TargetA.zeroCountingBound : WeilZeroConv.ZeroCountingBound` (m6, file
  `TargetA.lean`) — the Riemann–von Mangoldt bound `N(T) ≤ C T log T` for the nontrivial
  zeros in `|ρ| ≤ T`, unconditional.  Also `TargetA.weilConvergence : WeilEF.WeilConvergence`
  and the multiplicity-weighted `TargetA.exists_multiplicity_zeroCountingBound`.
  Method: `xi s = (1/2)(s(s-1)·completedRiemannZeta₀ s + 1)` is entire with `xi 0 = xi 1 = 1/2`
  and zeros exactly the nontrivial zeros (`XiBasic.xi_eq_zero_iff`); the Mellin
  representation of `completedRiemannZeta₀` gives `‖xi s‖ ≤ exp(C(‖s‖+3)·log(‖s‖+3))`
  for `‖s‖ ≥ 2` (`XiGrowth.exists_xi_bound`); Mathlib's
  `AnalyticOnNhd.sum_divisor_le` (Jensen) on `closedBall 0 T ⊂ closedBall 0 (2T)` gives
  the bound.  The chain is `ZeroStructure → XiBasic → GrowthTest → TopInt → LambdaBound →
  XiGrowth → TargetA → TargetAMultiplicity`.
* `WeilMP.mellinPerron : WeilContour.MellinPerron` (`MellinPerron.lean`, m7) — the
  truncated Mellin–Perron identity (3.3), unconditional: for `c > 1` and even real
  `C^∞` compactly supported `g`,
  `lineIntegralTrunc g c T → (primeSumGen g / 2 : ℂ)` as `T → ∞`.
* `WeilBallStrip.ballStripAgreement_of_zeroCounting : WeilZeroConv.ZeroCountingBound →
  WeilContour.BallStripAgreement` (`BallStripAgreement.lean`, m4).
* `WeilCritLineRe.tendsto_two_mul_critLineRePartial (hg : EvenRealTest g) :
  Tendsto (fun T : ℝ => 2 * critLineRePartial g T) atTop (𝓝 (archIntegral g))`
  (`CritLineRe.lean`, m4) — the real-part form of (3.6), unconditional.

## The reworked `CritLineIntegrable`

The literal `WeilContour.CritLineIntegrable` (absolute integrability on `ℝ` of
`t ↦ (-ζ'/ζ)(1/2 + it) · Φ_g(1/2 + it)` for every `EvenRealTest g`) is false whenever `ζ`
has a zero on `Re s = 1/2` with `Φ_g ≠ 0`; `CritLineDefect.lean` (m3) proves:

* `WeilAudit.not_integrable_critLine_of_critical_zero`
* `WeilAudit.critLinePartial_eq_zero_of_critical_zero` — Mathlib's `intervalIntegral` is `0`
  on a non-integrable function, so the literal complex truncation `critLinePartial` cannot
  be used at a critical-line zero
* `WeilAudit.critLineIntegrable_imp_no_critical_zero : CritLineIntegrable → ∀ t,
  riemannZeta (1/2 + I t) ≠ 0`
* `WeilAudit.zeroSet_eq_empty_of_critLineIntegrable_of_RH`

The replacements (`CorrectedReduction.lean`, `MultBasic.lean`, `BallStripMult.lean`):

* **principal-value form (real part).**  `WeilCritLineRe.critLineRePartial g T =
  (1/2π) ∫_{t∈(-T,T)} Re[(-ζ'/ζ)(1/2+it) Φ_g(1/2+it)] dt`,
  `ContourShiftReal` (the rectangle identity of `ContourShiftStrip` with
  `critLineRePartial` in place of `critLinePartial`), and
  * `explicitFormula31_of_mellinPerron_contourReal_ballStrip : MellinPerron →
    ContourShiftReal → BallStripAgreement → ExplicitFormula31`,
  * `explicitFormula31_of_zeroCounting_contourReal : ZeroCountingBound →
    ContourShiftReal → ExplicitFormula31` (with `MellinPerron` and `BallStripAgreement`
    discharged),
  * `explicitFormula_of_zeroCounting_contourReal`.
* **multiplicity-aware form.**  `SimpleNontrivialZeros := ∀ ρ, NontrivialZero ρ →
  analyticOrderNatAt riemannZeta ρ = 1`, `zeroMult ρ = (analyticOrderNatAt riemannZeta ρ : ℂ)`,
  `ContourShiftMult` (multiplicity-weighted residue shift), and
  * `contourShiftReal_of_mult : SimpleNontrivialZeros → ContourShiftMult →
    ContourShiftReal`,
  * `explicitFormula31_of_zeroCounting_contourMult_simple : ZeroCountingBound →
    SimpleNontrivialZeros → ContourShiftMult → ExplicitFormula31`,
  * `explicitFormula_of_zeroCounting_contourMult_simple`,
  * `MultZeroCountingBound` and `BallStripAgreementMult`, with
    `ballStripAgreementMult_of_multZeroCounting : MultZeroCountingBound →
    BallStripAgreementMult` and `ballStripAgreementMult_of_zeroCounting_of_simple :
    ZeroCountingBound → SimpleNontrivialZeros → BallStripAgreementMult`.

## Final assembly

`FinalAssembly.lean` combines Target A with the reworked contour reduction:

* `WeilCritLineRe.zeroCountingBound_unconditional : WeilZeroConv.ZeroCountingBound`
* `WeilCritLineRe.weilConvergence_unconditional : WeilEF.WeilConvergence`
* `WeilCritLineRe.ballStripAgreement_unconditional : WeilContour.BallStripAgreement`
* `WeilCritLineRe.multZeroCountingBound_unconditional : MultZeroCountingBound`
* `WeilCritLineRe.ballStripAgreementMult_unconditional : BallStripAgreementMult`
* `WeilCritLineRe.explicitFormula31_of_contourReal : ContourShiftReal → WeilEF.ExplicitFormula31`
* `WeilCritLineRe.explicitFormula_of_contourReal : ContourShiftReal → WeilEF.ExplicitFormula`
* `WeilCritLineRe.explicitFormula31_of_contourMult_simple : SimpleNontrivialZeros →
  ContourShiftMult → WeilEF.ExplicitFormula31`
* `WeilCritLineRe.explicitFormula_of_contourMult_simple`

## What remains a named hypothesis

After this fold the only open hypothesis in the literal (distinct-zero) form is

* `WeilCritLineRe.ContourShiftReal` (or, in the multiplicity-aware form,
  `WeilCritLineRe.SimpleNontrivialZeros` and `WeilCritLineRe.ContourShiftMult`).

In the multiplicity-corrected form it is `WeilCritLineRe.ContourShiftMult` alone:
`WeilCritLineRe.explicitFormula31Mult_of_multZeroCounting_contourMult :
MultZeroCountingBound → ContourShiftMult → ExplicitFormula31Mult` (m4) and
`ZC.explicitFormula31Mult_of_contourShiftMult : ContourShiftMult → ExplicitFormula31Mult`
(m1) need only the multiplicity-weighted zero counting, which is proved unconditionally
(`WeilMultZC.multZeroCountingBound` m3; `TargetA.exists_multiplicity_zeroCountingBound`
m6; `ZC.multZeroCountingBound` m1).
`WeilConverse` remains out of scope.  `WeilZeroConv.ZeroCountingBound` (Target A) and
`WeilEF.WeilConvergence` are now unconditional.

## Accepted submissions (swarm `smxv8777k`)

Six reports were accepted by the judge after clean-copy recompilation; the member
directories are copied verbatim under `m1/`, `m3/`, `m4/`, `m6/`, `m8/` (m7 is folded at
the top level as `MellinPerron.lean`, `Combined.lean`).

* **m4 (d9)** — the reworked critical-line hypothesis (`CritLineRe.lean`,
  `CorrectedReduction.lean`, `MultBasic.lean`, `BallStripMult.lean`), Target A
  (`TargetA.lean`, `FinalAssembly.lean`) and the multiplicity-corrected explicit formula:
  `MultOneSub.lean` (`analyticOrderNatAt_riemannZeta_one_sub`, `sum_strip_weighted_mult`),
  `CorrectedReductionMult.lean` (`ExplicitFormula31Mult`, `ExplicitFormulaMult`,
  `explicitFormula31Mult_of_mellinPerron_contourMult_ballStripMult`,
  `explicitFormula31Mult_of_multZeroCounting_contourMult`,
  `explicitFormula31Mult_of_zeroCounting_contourMult_simple`,
  `explicitFormula31_of_mult_of_simple`), `FinalAssembly.lean`
  (`explicitFormula31_of_contourReal`, `explicitFormula31_of_contourMult_simple`,
  `explicitFormula31Mult_of_contourMult_simple`, …), `Axioms.lean` (41 theorems).
* **m3 (d8)** — the audit: `Audit2_CritLine.lean` (`CritLineIntegrable` refuted at a
  critical-line zero), `Audit3_Multiplicity.lean`, `Audit4_Simplicity.lean`
  (`simple_zeros_of_explicitFormula31_of_mult_of_RH`), `Audit5_ContourDefect.lean`,
  `MultZeroCounting.lean` (`WeilMultZC.multZeroCountingBound`, unconditional
  multiplicity-weighted Riemann–von Mangoldt bound), `Axioms.lean` (32 theorems).
* **m8 (d4)** — the symmetric principal-value route: `CritLineAux.lean`
  (`digamma_re_bound`), `CritLineFix.lean` (`critLinePV`, `integrable_psiR_phi`,
  `tendsto_two_mul_critLinePV`, `ContourShiftStripPV`,
  `explicitFormula31_of_hypotheses' : MellinPerron → ContourShiftStripPV →
  BallStripAgreement → ExplicitFormula31`), `RefuteCritLine.lean`
  (`not_integrable_critLine_of_zero`), `Axioms.lean`.
* **m1 (d1)** — an independent Target A proof (`ZeroCountingProof.lean` via
  `xiF s = s(s-1)completedRiemannZeta₀ s + 1`, `FM.lean`, `GammaBound.lean`,
  `ZetaGrowth.lean`, `Growth.lean`), `MultZeroCounting.lean`
  (`ZC.multZeroCountingBound`), `MultForM4.lean`
  (`ZC.multZeroCountingBound_WeilCritLineRe : WeilCritLineRe.MultZeroCountingBound`),
  `FinalAssembly.lean`, `FullAssembly.lean`
  (`ZC.explicitFormula31Mult_of_contourShiftMult : ContourShiftMult →
  ExplicitFormula31Mult`, `ZC.explicitFormula31_of_contourShiftMult_simple`),
  `AxiomCheck*.lean`.
* **m6 (d6)** — Target A (`TargetA.lean`, `XiGrowth.lean`, `XiBasic.lean`,
  `ZeroStructure.lean`, `AuxBounds.lean`, `IntegralBounds.lean`, `LambdaBound.lean`),
  multiplicity (`TargetAMultiplicity.lean`), zero-sum convergence
  (`ZeroSumConvergence.lean`: `TargetA.exists_tendsto_zeroSum`,
  `exists_tendsto_multiplicity_zeroSum`, engine `exists_tendsto_weighted_zeroSum`),
  `Axioms.lean`.

The top-level files are the assembled canonical interface; the subdirectories hold the
accepted submissions verbatim (each self-contained, `LEAN_PATH="$PWD:$LEAN_PATH"`).

## Files

| file | source | contents |
|---|---|---|
| `WeilEFBase.lean` | copy of `weil_explicit_formula.lean` | the base file (namespace `WeilEF`) |
| `Contour.lean` | copy of `leftovers/m4_contour/Contour.lean` | definitions `MellinPerron`, `ContourShiftStrip`, `BallStripAgreement`, `CritLineIntegrable`; (3.5) unconditional; (3.6) conditional; `explicitFormula31_of_hypotheses` |
| `WeilZeroConv.lean`, `ZeroCounting.lean` | copies of `leftovers/m1_convergence/` | `ZeroCountingBound`, `weilConvergence_of_zeroCounting`, `norm_Phi_le` |
| `GaussDigammaProof.lean` | copy of `unconditional/GaussDigammaProof.lean` | used by `CritLineRe.lean` for the Gauss representation |
| `MellinPerron.lean` | m7 | `WeilMP.mellinPerron : MellinPerron` |
| `BallStripAgreement.lean` | m4 | `WeilBallStrip.ballStripAgreement_of_zeroCounting` and variants |
| `CritLineRe.lean` | m4 | `WeilCritLineRe.critLineRePartial`, `tendsto_two_mul_critLineRePartial` |
| `MultBasic.lean`, `BallStripMult.lean` | m4 | multiplicity-aware definitions and bounds |
| `CorrectedReduction.lean` | m4 | `ContourShiftReal`, `ContourShiftMult`, the reworked reduction theorems |
| `CritLineDefectA.lean`, `CritLineDefect.lean` | m3 | the defect theorem for the literal `CritLineIntegrable` |
| `Combined.lean` | m7 | the literal interface `ZeroCountingBound → ContourShiftStrip → CritLineIntegrable → ExplicitFormula31` (with `MellinPerron` discharged) |
| `ZeroStructure.lean`, `XiBasic.lean`, `GrowthTest.lean`, `TopInt.lean`, `LambdaBound.lean`, `XiGrowth.lean` | m6 | analytic bounds for Target A: `xi`, its zero set, Mellin/Gamma bounds, circle growth `XiGrowth.exists_xi_bound` |
| `TargetA.lean`, `TargetAMultiplicity.lean` | m6 | `TargetA.zeroCountingBound`, `TargetA.weilConvergence`, `TargetA.exists_multiplicity_zeroCountingBound` |
| `FinalAssembly.lean` | — | Target A + the corrected contour reduction: `explicitFormula31_of_contourReal`, `explicitFormula31_of_contourMult_simple`, unconditional `zeroCountingBound`, `weilConvergence`, `ballStripAgreement` |
| `Check.lean` | — | `#check` and `#print axioms` for the main declarations |

## Rebuild

```bash
cd results/lean/weil_positivity/contour
LEAN_PATH="$PWD:$LEAN_PATH" lean -o WeilEFBase.olean WeilEFBase.lean
LEAN_PATH="$PWD:$LEAN_PATH" lean -o Contour.olean Contour.lean
LEAN_PATH="$PWD:$LEAN_PATH" lean -o GaussDigammaProof.olean GaussDigammaProof.lean
LEAN_PATH="$PWD:$LEAN_PATH" lean -o WeilZeroConv.olean WeilZeroConv.lean
LEAN_PATH="$PWD:$LEAN_PATH" lean -o ZeroCounting.olean ZeroCounting.lean
LEAN_PATH="$PWD:$LEAN_PATH" lean -o BallStripAgreement.olean BallStripAgreement.lean
LEAN_PATH="$PWD:$LEAN_PATH" lean -o MellinPerron.olean MellinPerron.lean
LEAN_PATH="$PWD:$LEAN_PATH" lean -o MultBasic.olean MultBasic.lean
LEAN_PATH="$PWD:$LEAN_PATH" lean -o BallStripMult.olean BallStripMult.lean
LEAN_PATH="$PWD:$LEAN_PATH" lean -o CritLineRe.olean CritLineRe.lean
LEAN_PATH="$PWD:$LEAN_PATH" lean -o CorrectedReduction.olean CorrectedReduction.lean
LEAN_PATH="$PWD:$LEAN_PATH" lean -o CritLineDefectA.olean CritLineDefectA.lean
LEAN_PATH="$PWD:$LEAN_PATH" lean -o CritLineDefect.olean CritLineDefect.lean
LEAN_PATH="$PWD:$LEAN_PATH" lean -o Combined.olean Combined.lean
LEAN_PATH="$PWD:$LEAN_PATH" lean -o ZeroStructure.olean ZeroStructure.lean
LEAN_PATH="$PWD:$LEAN_PATH" lean -o XiBasic.olean XiBasic.lean
LEAN_PATH="$PWD:$LEAN_PATH" lean -o GrowthTest.olean GrowthTest.lean
LEAN_PATH="$PWD:$LEAN_PATH" lean -o TopInt.olean TopInt.lean
LEAN_PATH="$PWD:$LEAN_PATH" lean -o LambdaBound.olean LambdaBound.lean
LEAN_PATH="$PWD:$LEAN_PATH" lean -o XiGrowth.olean XiGrowth.lean
LEAN_PATH="$PWD:$LEAN_PATH" lean -o TargetA.olean TargetA.lean
LEAN_PATH="$PWD:$LEAN_PATH" lean -o TargetAMultiplicity.olean TargetAMultiplicity.lean
LEAN_PATH="$PWD:$LEAN_PATH" lean -o FinalAssembly.olean FinalAssembly.lean
LEAN_PATH="$PWD:$LEAN_PATH" lean Check.lean
```

## Leftover drafts (not accepted): m2 and m5

The two members that ended without a submission left compiling material; it is copied
here and is **not** part of the accepted results.

* **m5 (d7), `m5/`** — the whole Hadamard/Weil-1952 chain compiles (13 files, exit 0, no
  `sorry`/`admit`/`native_decide`/`axiom`, axioms `[propext, Classical.choice, Quot.sound]`).
  Main theorem `WeilHadamard.explicitFormula31_of_hadamard : HadamardIntegralIdentity →
  MellinPerronAt2 → ArchimedeanRe2Limit → AllNontrivialZerosSimple →
  WeilZeroConv.ZeroCountingBound → WeilEF.ExplicitFormula31` — a conditional reduction
  whose own named hypotheses are `HadamardIntegralIdentity` and `ArchimedeanRe2Limit`
  (`MellinPerronAt2` is a special case of m7's `MellinPerron`, `ZeroCountingBound` is
  Target A, `AllNontrivialZerosSimple` is open).  See `m5/NOTE.md`.
* **m2 (d5), `m2/`** — the four helper files `RectResidue.lean` (namespace `RectTest`: the
  rectangular residue theorem `rectBoundary_eq_sum_residues`),
  `ZetaLocal.lean` (`riemannZeta_local_factor`, `neg_logDeriv_zeta_eventuallyEq_one`),
  `Exp.lean` and the earlier `TestRect.lean` compile cleanly (each imports `Mathlib`
  only) and are copied here; the main draft `ContourShift.lean` does **not** compile
  as-is (errors at lines 723 and 782) and is not folded.  See `m2/NOTE.md`.

## Second round: swarm `smxva4tu4` on `ContourShiftReal` — accepted: m3 (d2), m1 (d7), m6 (d6), m4 (d5), m7 (d8), m2 (d4), m5 (d3)

* **m2 (d4)** — PV bridge / critical-line interpolation (folded under `smxva4tu4/m2/`,
  44 `.lean` + `REPORT.md` + `build.sh`, 61 theorems, axioms clean):
  `critLineRePartial_cast_eq_critLinePV`, `contourShiftReal_iff_contourShiftStripPV`,
  `contourShiftReal_iff_explicitFormula31`, `contourShiftMult_iff_explicitFormula31Mult`,
  `contourShiftReal_iff_re` / `contourShiftMult_iff_re`,
  `HorizontalGrowthBoundStrip : Prop := ∀ c>1, ∃ C ≥ 0, ∃ A < 1, ∀ T ≥ 2,
  ¬ExceptionalHeight T → ∀ σ ∈ [1/2, c], ‖logDeriv riemannZeta (σ ± iT)‖ ≤ C T^A`,
  `criticalLineBoundaryLimit_proved`,
  `contourShiftMult_of_horizontalGrowthBoundStrip : HorizontalGrowthBoundStrip → ContourShiftMult`,
  `explicitFormula31Mult_of_horizontalGrowthBoundStrip`,
  `contourShiftReal_of_horizontalGrowthBoundStrip_and_simple`.
* **m5 (d3)** — Hadamard/Weil-1952 route (folded under `smxva4tu4/m5/`, 30 `.lean` +
  `REPORT.md`, 20 theorems, axioms clean):
  `WeilHadamard.archimedeanRe2Limit : ArchimedeanRe2Limit` (unconditional),
  `archIntegral_eq_Ioo`, `tendsto_arch_general`, `summable_zeroMult_Phi`,
  `tendsto_sum_zeroSet_mult_Phi`,
  `explicitFormula31Mult_of_hadamard : HadamardIntegralIdentity → ExplicitFormula31Mult`,
  `contourShiftMult_of_hadamard : HadamardIntegralIdentity → ContourShiftMult`,
  `contourShiftReal_of_hadamard_simple : HadamardIntegralIdentity → SimpleNontrivialZeros
  → ContourShiftReal`, `explicitFormula31_of_hadamard_simple`,
  `hadamardIntegralIdentity_iff_explicitFormula31Mult`,
  `contourShiftMult_iff_hadamardIntegralIdentity`.
* **m4 (d5)** — Fourier/Dirichlet side (folded under `smxva4tu4/m4/`, 35 `.lean` +
  `REPORT.md` + `rebuild.sh`, 29 theorems, axioms clean):
  `contourShiftMult_iff_explicitFormula31Mult`, `contourShiftReal_iff_explicitFormula31`,
  `tendsto_zeroSum_of_contourShiftMult`/`_Real`, `exists_tendsto_contourErrorMult`/`_Real`
  (the contour error always converges), `tendsto_contourErrorMult_zero_iff_zeroSum`,
  `summable_zeroMult_Phi`, `contourShiftMult_iff_tsum_value`,
  `contourShiftReal_iff_tsum_value`, `exists_Phi_decay_strip_pow`,
  `tendsto_horizontal_of_poly_bound_gen`, `horizontalEdgeVanishing_of_poly_bound`,
  `HorizontalEdgeVanishing`, `tendsto_lineIntegralTrunc_eq_tsum`,
  `primeSumGen_eq_two_mul_tsum`, `analyticOrderNatAt_riemannZeta_le_of_nontrivialZero`.
* **m7 (d8)** — reflection symmetry / real structure (folded under `smxva4tu4/m7/`, 27
  `.lean` + `REPORT.md` + `build.sh`, 63 theorems, axioms clean):
  `lineIntegralTrunc_conj`, `lineIntegralTrunc_im_eq_zero`,
  `analyticOrderNatAt_riemannZeta_conj`, `summable_zero_Phi_mult`,
  `contourShiftReal_iff_zeroTsum_eq`, `contourShiftMult_iff_zeroTsumMult_eq`,
  `ZeroSumValueIdentity ↔ ContourShiftReal`, `tsum_reflection_pair`,
  `contourShiftReal_iff_halfPlane`, `contourShiftReal_iff_weightedTsum`,
  `contourShiftMult_iff_of_contourShiftReal`, `contourShiftReal_iff_of_contourShiftMult`.
* **m1 (d7)** — vertical-line `c`-invariance (folded under `smxva4tu4/m1/`, 13 `.lean` +
  `REPORT.md`, clean-copy build exit 0, 22 theorems, axioms clean):
  `WeilCritLineDV.exists_norm_logDeriv_riemannZeta_le` (‖ζ'/ζ‖ ≤ B on Re s ≥ c0 > 1),
  `exists_Phi_decay_strip`, `lineIntegralTrunc_sub_eq_integral` (exact Cauchy–Goursat
  identity), `norm_lineIntegralTrunc_sub_le_const` (‖lineIntegralTrunc g c2 T −
  lineIntegralTrunc g c1 T‖ ≤ B·Cg·(c2−c1)/(π(1+T²))), `tendsto_lineIntegralTrunc_sub`,
  `hasDerivAt_lineIntegralTrunc` / `_contourShiftMultError` / `_contourShiftRealError`,
  `contourShiftMult_iff_at_two`, `contourShiftReal_iff_at_two`, `contourShiftMult_at_iff`,
  `contourShiftReal_at_iff`, `contourShiftMult_iff_zeroSum`,
  `contourShiftReal_iff_zeroSum`, `explicitFormula31_of_at_two_mult_simple`,
  `explicitFormula31_of_at_two_real`.
* **m6 (d6)** — height-variable regularity / exceptional-`T` reduction (folded under
  `smxva4tu4/m6/`, 29 `.lean` + `REPORT.md`, 18 theorems, axioms clean):
  `WeilHeight.ExceptionalHeight`, `exists_good_height_near`,
  `continuous_lineIntegralTrunc`, `continuous_critLineRePartial`, Lipschitz increments,
  `norm_strip_mult_sub_le` / `norm_strip_sub_le`, `tendsto_jumpMult`, `tendsto_jumpReal`,
  `tendsto_zero_of_generic_bound`, `tendsto_contourErrMult_of_generic` /
  `tendsto_contourErrReal_of_generic`, `contourShiftMult_of_generic` /
  `contourShiftReal_of_generic`, `contourShiftMult_iff_generic`,
  `contourShiftReal_iff_generic` (equivalence with `GenericContourShiftMult` /
  `GenericContourShiftReal`), `explicitFormula31_of_generic_mult_simple`,
  `explicitFormula31_of_generic_real`.
* **m3 (d2)** — equivalence/obstruction (folded verbatim under `smxva4tu4/m3/`, 30
  `.lean` files + `REPORT.md`; clean-copy build exit 0, axioms clean):
  * `contourShiftReal_iff_explicitFormula31 : ContourShiftReal ↔ WeilEF.ExplicitFormula31`
    and `contourShiftMult_iff_explicitFormula31Mult : ContourShiftMult ↔ ExplicitFormula31Mult`
    (also the `ExplicitFormula` and `ExplicitFormulaMult` forms): the contour shifts are
    equivalent to the explicit formulas, not only sufficient;
  * `contourShiftReal_iff_at_two`, `contourShiftMult_iff_at_two`: it suffices to prove
    the single line `c = 2`;
  * the multiplicity defect `contourDefectMult = contourDefectReal + stripMultDefect`
    with `stripMultDefect g T = ∑ ρ ∈ stripSet T, (m_ρ − 1) w_ρ Φ_g(ρ)`: any two of
    `ContourShiftReal`, `ContourShiftMult`, `StripMultDefectVanishes` imply the third;
  * `stripMultDefectVanishes_iff_simple_of_RH`, and under RH + `ContourShiftMult`,
    `ContourShiftReal ↔ SimpleNontrivialZeros`
    (`contourShiftReal_iff_simpleNontrivialZeros_of_contourMult_of_RH`); a hypothetical
    multiple zero refutes `ContourShiftReal`
    (`not_contourShiftReal_of_multipleZero_of_RH`);
  * `sum_strip_weighted_of_one_sub_invariant`: the 1/2 weight identity for any weight
    invariant under ρ ↦ 1 − ρ.

  Consequence: the single remaining analytic input is `ContourShiftMult` (equivalent to
  `ExplicitFormula31Mult`); the literal distinct-zero `ContourShiftReal` (equivalent to
  `ExplicitFormula31`) additionally requires `SimpleNontrivialZeros` (open even under RH).

### Leftover draft from the second round: `smxva4tu4/m8` (not accepted)

m8 (direction d1, rectangle residue route) ended without a submission; its draft is
folded as a **leftover** under `smxva4tu4/m8/` (34 `.lean` files + `REPORT.md` +
`Axioms.out` + `build.sh` + `NOTE.md`) because it compiles cleanly (clean-copy rebuild
exit 0; no `sorry`/`admit`/`native_decide`/`axiom`; 14 axioms lines all clean).  It
reduces `ContourShiftMult` to the single hypothesis `WeilCSM.HorizontalGrowthHalf`:
`∀ c > 1, ∃ C ≥ 0, ∃ A < 2, ∀ T ≥ 2, ∀ σ ∈ [1/2, c], ‖logDeriv riemannZeta (σ ± iT)‖ ≤ C T^A`,
via `WeilCSM.contourShiftMult_of_horizontalGrowthBound`,
`WeilCSM.explicitFormula31Mult_of_horizontalGrowthBound`,
`WeilCSM.contourShiftReal_of_horizontalGrowthBound_simple` and
`WeilCSM.explicitFormula31_of_horizontalGrowthBound_simple`; the boundary/rectangle
ingredients are `contour_identity_half`, `tendsto_lineIntegralTrunc_half`,
`tendsto_horizontal_half`.  Same missing input as m2, with the weaker exponent A < 2.


### Third round: `smxvckdmw/m4` (accepted, direction d2) — refutation of the literal pointwise bounds and an averaged reduction

Clean-copy rebuild exit 0 (`.scratch/verify_v4_m4`, 51 `.lean` files + `REPORT.md` +
`build.sh` + `Axioms.txt`); 24 `#print axioms` entries all `[propext, Classical.choice, Quot.sound]`;
no `sorry`/`admit`/`native_decide`/`axiom`.  The 47 copied dependency files are
byte-identical to the canonical sources in this directory.

* **Refutation (`Refute.lean`, namespace `WeilRefute`).**
  `ZeroInStrip c := ∃ ρ, NontrivialZero ρ ∧ 1/2 ≤ ρ.re ∧ ρ.re ≤ c ∧ 2 ≤ |ρ.im|`
  (true but not available in Mathlib).  `tendsto_norm_logDeriv_at_analytic_zero`,
  `analyticOrderAt_riemannZeta_ne_top`, `tendsto_norm_logDeriv_riemannZeta_at_nontrivialZero`
  (`‖ζ'/ζ‖ → ∞` at every nontrivial zero), `false_of_pointwise_bound_above_zero`,
  `not_horizontalGrowthBoundStrip_of_zero : 1 < c → ZeroInStrip c → ¬ HorizontalGrowthBoundStrip`,
  `not_pointwise_poly_bound_of_zero`, `not_weilCSM_horizontalGrowthBound_of_zero`,
  `not_weilCSM_horizontalGrowthHalf_of_zero : 1 < c → ZeroInStrip c → ¬ WeilCSM.HorizontalGrowthHalf`:
  the literal pointwise strip bounds are false given `ZeroInStrip c`, because the
  non-exceptional heights are dense near the zero ordinate (`WeilHeight.exists_good_height_near`).
* **Averaged hypothesis (`Averaged.lean`, namespace `WeilAveraged`).**
  `slabL c t := ∫⁻ x in Ioc (1/2) c, ofReal ‖logDeriv riemannZeta (x + t I)‖`,
  `LocalAverageLogDerivBound := ∀ c > 1, ∃ C ≥ 0, ∃ A, ∀ T ≥ 2, ∀ δ ∈ (0,1],
  ∫⁻ t in Ioc T (T+δ), slabL c t ≤ ofReal (C δ T^A)` (unaffected by the poles: the
  exceptional heights are countable).
  `tendsto_contourErrMult_of_localAverageLogDerivBound`,
  `contourShiftMult_of_localAverageLogDerivBound : LocalAverageLogDerivBound → ContourShiftMult`,
  `explicitFormula31Mult_of_localAverageLogDerivBound : … → ExplicitFormula31Mult`,
  `contourShiftReal_of_localAverageLogDerivBound_and_simple : … → SimpleNontrivialZeros → ContourShiftReal`.
  Ingredients: `contourErrMult_re_eq_neg_hcorr`, `contourErrMult_im_zero`,
  `exists_contourErrMult_approx_lipschitz`, `continuousOn_logDeriv_horizontal`,
  `norm_horizontal_integral_le_integral_good`, `norm_hcorrHalf_le_integral` (arbitrary order `N`
  from `WeilFourier.exists_Phi_decay_strip_pow`), `countable_exceptionalHeight`,
  `zeroSum_eventually_const`, `measurable_contourErrMult`, `slabL_eq_ofReal_integral`,
  `ofReal_norm_contourErrMult_le`, `lintegral_contourErrMult_le_slab`,
  `exists_small_norm_of_lintegral_bound`.  The averaged bound itself is not proved.


### Third round (swarm `smxvckdmw`), remaining accepted members: `m2`, `m3`, `m5`, `m6`, `m8`

All five directories were clean-copy rebuilt under `.scratch/verify_v5_*` (exit 0), contain
no `sorry`/`admit`/`native_decide`/`axiom`, all `#print axioms` lines are exactly
`[propext, Classical.choice, Quot.sound]`, and their copied dependency files are
byte-identical to the canonical sources in this directory (44, 42, 36, 43, 47 files
respectively).

**m2 (d3) — functional-equation reflection (`WeilReflect`).** `DigammaBound.lean`,
`Reflection.lean`, `MainResults.lean`, `Edges.lean`: `chiLogDeriv s = log(2π) − ψ(1−s) + (π/2)cot(πs/2)`;
`norm_chiLogDeriv_le : ‖χ′/χ(σ+iT)‖ ≤ C√|T|`; `logDeriv_riemannZeta_reflection :
ζ′/ζ(s) = χ′/χ(s) − ζ′/ζ(1−s)`; `exists_norm_logDeriv_left_le : ‖ζ′/ζ(σ+iT)‖ ≤ C√|T|`
on 1−c ≤ σ ≤ −ε; `ReflectedStripGrowth`;
`reflectedStripGrowth_iff_horizontalGrowthBoundStrip : ReflectedStripGrowth ↔ HorizontalGrowthBoundStrip`;
`contourShiftMult_of_reflectedStripGrowth`, `explicitFormula31Mult_of_reflectedStripGrowth`,
`contourShiftReal_of_reflectedStripGrowth_and_simple`,
`explicitFormula31_of_reflectedStripGrowth_simple`; `topEdge_add_conj_reflected`,
`tendsto_topEdge_iff_reflected`, `tendsto_topEdge_re_symmetric`.

**m8 (d5) — paired Hadamard zero sum (`WeilZeroSum`).** `ZSBasic.lean`, `ZSBound.lean`,
`ZSTsum.lean`, `ZSTsumBound.lean`, `ZeroSumMain.lean`: `XiLogDerivSum` (paired Hadamard
identity for ξ′/ξ), `exists_tsum_bound` (‖∑′‖ ≤ C|Im s|^12 at separation |Im s|^{-10}),
`exists_logDeriv_zeta_good_bound` (XiLogDerivSum → ‖ζ′/ζ(s)‖ ≤ C|Im s|^13),
`goodHeight_exists_ge`, `GoodSequenceBound`, `goodSequenceBound_of_xiLogDerivSum`,
`contourShiftMult_of_goodSequenceBound : GoodSequenceBound → ContourShiftMult`,
`contourShiftMult_of_xiLogDerivSum`, `explicitFormula31Mult_of_xiLogDerivSum`,
`explicitFormula31_of_xiLogDerivSum_simple`.

**m3 (d8) — no-go, sharpness, Titchmarsh bridge (`WeilNoGo`, `WeilSharp`).** `NoGo.lean`:
`not_softStripBound : ¬ SoftStripBound` via f(s) = λ exp(−K/(s+1/2−iT₀)).
`Sharpness.lean`: `exists_bad_height_near_zero`, `no_poly_bound_of_predicate_accumulates`,
`not_horizontalGrowthBoundStrip_of_zeroInStrip`, `horizontalGrowthBoundStrip_imp_goodHeightGrowthBound`.
`GoodHeightReduction.lean` (from m7 finding f3) and `NoHSignature.lean`:
`WeilCritLineRe.contourShiftMult_of_goodHeightGrowthBound : GoodHeightGrowthBound → ContourShiftMult`,
`explicitFormula31Mult_of_goodHeightGrowthBound`,
`contourShiftReal_of_goodHeightGrowthBound_and_simple`,
`explicitFormula31_of_goodHeightGrowthBound_simple`.
`TitchmarshBridge.lean`: `WeilSharp.PartialFractionBound`,
`goodHeightGrowthBound_of_partialFractionBound : PartialFractionBound → GoodHeightGrowthBound`,
`contourShiftMult_of_partialFractionBound`, `explicitFormula31Mult_of_partialFractionBound`,
`explicitFormula31_of_partialFractionBound_simple`. `Main.lean`: `goodHeightGrowthBound_iff`,
`contourShiftMult_of_goodHeight`, `explicitFormula31Mult_of_goodHeight`,
`contourShiftReal_of_goodHeight_and_simple`, `explicitFormula31_of_goodHeight_and_simple`.

**m6 (d7) — 3-4-1, right strip, integrated formulation (`WeilZeroFree`).** `ThreeFourOne.lean`:
`three_four_one`, `norm_logDeriv_le_sum`, `re_neg_logDeriv_eq_sum`, `re_logDeriv_le_neg_logDeriv_re`.
`RightStrip.lean`: `tsum_w_le`, `norm_logDeriv_le_right : T ≥ 2 → 1+1/(2 log T) ≤ σ → ‖ζ′/ζ(σ+iT)‖ ≤ 32(log4+4)T^{1/2}`.
`IntegratedReduction.lean`: `LeftHorizontalEdgeVanishing`,
`contourShiftMult_of_leftHorizontalEdgeVanishing : LeftHorizontalEdgeVanishing → ContourShiftMult`
(+`explicitFormula31Mult_...`, `contourShiftReal_..._and_simple`, `explicitFormula31_..._and_simple`),
`LeftStripGrowthBound`, `contourShiftMult_of_leftStripGrowthBound`.
`ZeroFreeConditional.lean`: `exists_re_neg_logDeriv_le_pole`, `HalfPlaneLogDerivLinear`,
`LocalRegularLinear`, `zero_free_region_of_linear_halfPlane_and_local`.

**m5 (d4) — the last analytic input closed (`GoodHeight`).** `ZetaBehav.lean`, `BCStep.lean`,
`GoodHeightBound.lean`, `GoodHeightSeq.lean`, `Reduction.lean`:
`Gamma_lower_bound_strip`, `zeta_upper_exp`, `zeta_at_two_lower_aux`, `exists_local_log`,
`bc_step`, `GoodHeight η T := ∀ ρ, NontrivialZero ρ → η ≤ |T − |ρ.im||`,
`logDeriv_bound_strip`, `logDeriv_bound_of_good : 0<γ → γ≤1/16 → ∀ c>1, ∃ C>0, ∃ A≥0, ∀ T≥16, GoodHeight (γ/log(T+2)) T → ∀ σ∈[1/2,c], ‖ζ′/ζ(σ+iT)‖ ≤ C T^A`,
`exists_good_height_seq`, `tendsto_horizontal_plus_seq`,
**`contourShiftMult_of_good_heights : WeilCritLineRe.ContourShiftMult`** (unconditional),
`explicitFormula31Mult_unconditional : WeilCritLineRe.ExplicitFormula31Mult`,
`explicitFormulaMult_unconditional : WeilCritLineRe.ExplicitFormulaMult`,
`explicitFormula31_of_simple_unconditional : WeilCritLineRe.SimpleNontrivialZeros → WeilEF.ExplicitFormula31`.


### Third round leftovers (swarm `smxvckdmw`): `m1` and `m7` (labelled leftovers, not accepted)

Both ended without a submission and are folded verbatim as **labelled leftovers** with a
`NOTE.md` each; neither is an accepted result, and both are superseded by m5's
unconditional `GoodHeight.contourShiftMult_of_good_heights`.

* **`smxvckdmw/m1/` (d9, run ended without a solution; 48 `.lean` files + 6 compiler
  logs + `NOTE.md`).**  Clean rebuild in `.scratch/verify_v5_m1b` exits 0; no
  `sorry`/`admit`/`native_decide`/`axiom`; `AxiomCheck.lean` exits 0 with 18 `#print
  axioms` lines all `[propext, Classical.choice, Quot.sound]`.  Contents:
  `ZetaStripGrowth.zeta_strip_growth`, `zeta_deriv_strip_growth` (polynomial growth of
  `ζ`, `ζ'` of degree 2 on `1/2 ≤ Re s ≤ c` via `F_bound_strip` for
  `F z = ζ₁ z / (z+2)^3` and Cauchy's estimate); `GammaVertical.norm_Gamma_vertical_le_abs`
  (vertical Gamma bound from `Gamma_contour_shift`); `ZC.Gamma_le_exp_mul_log`;
  `GoodHeightReduction.GoodHeight T := ∀ ρ, NontrivialZero ρ → 1 / T^2 ≤ |ρ.im − T|`,
  `exists_goodHeight_interval`, `GoodHeightBound`,
  `contourShiftMult_of_goodHeightBound : GoodHeightBound → ContourShiftMult`,
  `GoodHeightLowerBound`, `goodHeightBound_of_lowerBound : GoodHeightLowerBound →
  GoodHeightBound`, `contourShiftMult_of_goodHeightLowerBound`; `Corollaries.lean`:
  `explicitFormula31Mult_of_goodHeightBound`, `explicitFormula31_of_goodHeightBound_simple`,
  `explicitFormula31Mult_of_goodHeightLowerBound`,
  `explicitFormula31_of_goodHeightLowerBound_simple`.
* **`smxvckdmw/m7/` (d1, run stopped without a submission; 54 `.lean` files + `REPORT.md`
  + `build.sh` + `.out` logs + `NOTE.md`).**  `GoodHeight.lean` (namespace
  `WeilCritLineRe`): `GoodHeight`, `GoodHeightGrowthBound` (any exponent `A`),
  `exists_goodHeight_near`, `exists_hcorrHalf_bound_goodheight`,
  `contourErrMult_asymptotic_lipschitz`, `tendsto_zero_of_good_bound`,
  `tendsto_contourErrMult_of_goodHeightGrowthBound`,
  `contourShiftMult_of_goodHeightGrowthBound : GoodHeightGrowthBound → ContourShiftMult`,
  and its explicit-formula corollaries.  `XiBound.lean` / `ZetaLogDeriv.lean` (namespace
  `WeilXiBound`): `XiLogNormLowerBound`, `local_xi_logDeriv_bound`,
  `norm_logDeriv_le_of_ball`, `exists_differentiable_log_on_ball`, `DigammaGrowthBound`,
  `logDeriv_GammaR_eq`, `logDeriv_zeta_eq`.  `FinalAssembly.lean`:
  `WeilXiBound.goodHeightGrowthBound_of : XiLogNormLowerBound → DigammaGrowthBound →
  GoodHeightGrowthBound`; `Combined.lean`: `contourShiftMult_of_analytic_inputs`,
  `explicitFormula31Mult_of_analytic_inputs`, `contourShiftReal_of_analytic_inputs_simple`,
  `explicitFormula31_of_analytic_inputs_simple`.  **Module-name collision repaired (20
  December 2026)**: as left, its `FinalAssembly.lean` replaced the canonical module of
  the same name (namespace `WeilXiBound`, importing `ZetaLogDeriv`, `GoodHeight`,
  `XiBound`), so the flat import graph had the cycle `FinalAssembly → ZetaLogDeriv →
  GoodHeight → CondAssembly → … → PVBridge → FinalAssembly`.  The member's module is now
  `XiFinalAssembly.lean`, the canonical `FinalAssembly.lean` is restored, and `Combined`,
  `Check2`, `TA` import `XiFinalAssembly`; the directory now compiles as a whole (54
  files, all exit 0 in `results/lean_sweep_nested.txt`; clean rebuild `.scratch/verify_m7fix`
  exit 0).  The member's report records that `Combined.lean` was never recompiled and
  that `XiLogNormLowerBound` and `DigammaGrowthBound` were left unproved.
