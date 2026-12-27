# Member m4 report — swarm `smxv8777k`

All files are in `.ultramath/smxv8777k/m4/` and compile with Lean 4.33.1 against the
prebuilt Mathlib (`LEAN_PATH="$PWD:$LEAN_PATH"`). No `sorry`, `admit`, `native_decide`,
or `axiom` occurs in the new files; every `#print axioms` line is
`[propext, Classical.choice, Quot.sound]`.

## Headline results

1. **Target A (`WeilZeroConv.ZeroCountingBound`) is proved unconditionally** in this
   directory: `WeilCritLineRe.zeroCountingBound_unconditional` (and
   `TargetA.zeroCountingBound`).  The proof builds on member m6's files
   (`GrowthTest.lean`, `TopInt.lean`, `LambdaBound.lean`, `ZeroStructure.lean`,
   `XiBasic.lean`, `XiGrowth.lean`, `TargetA.lean`), copied verbatim except for small
   interface repairs in `TargetA.lean`; the analytic growth estimate is
   `XiBasic.exists_xi_bound : ∃ C > 0, ∀ s, 2 ≤ ‖s‖ → ‖ξ(s)‖ ≤ exp(C (‖s‖+3) log(‖s‖+3))`,
   and Jensen's inequality `AnalyticOnNhd.sum_divisor_le` turns it into the zero count.
   Consequently `WeilCritLineRe.weilConvergence_unconditional : WeilEF.WeilConvergence`
   and `WeilCritLineRe.ballStripAgreement_unconditional : WeilContour.BallStripAgreement`
   are also unconditional.

2. **The critical-line hypothesis `CritLineIntegrable` is replaced by an unconditional
   real-part identity**.  `WeilCritLineRe.tendsto_two_mul_critLineRePartial` proves
   `2 * critLineRePartial g T → archIntegral g`, where
   `critLineRePartial g T = (1/2π) ∫_{-T}^{T} Re[(-ζ'/ζ)(1/2+it) Φ_g(1/2+it)] dt`.
   This integral is genuinely in `L¹(ℝ)`; the literal complex `critLinePartial` is not
   integrable across critical-line zeros (and Mathlib's `integral_undef` makes it `0`).

3. **Target B is reduced to a single corrected analytic hypothesis**:
   - `WeilCritLineRe.explicitFormula31_of_contourReal : ContourShiftReal → WeilEF.ExplicitFormula31`
     (and `explicitFormula_of_contourReal` for `ExplicitFormula`), where `ContourShiftReal`
     is `ContourShiftStrip` with `critLinePartial` replaced by `critLineRePartial`.
   - `WeilCritLineRe.explicitFormula31_of_contourMult_simple :
       SimpleNontrivialZeros → ContourShiftMult → WeilEF.ExplicitFormula31`
     (multiplicity-corrected contour shift + simplicity of all nontrivial zeros).
   - `WeilCritLineRe.explicitFormula31Mult_of_contourMult_simple :
       SimpleNontrivialZeros → ContourShiftMult → ExplicitFormula31Mult`
     (multiplicity-weighted variant, no simplicity needed for the weighted statement
     beyond using it to identify weights with 1; see below).
   All `ZeroCountingBound`, `MellinPerron` (member m7's unconditional proof),
   `BallStripAgreement`, and the critical-line bottleneck are discharged.

4. **Remaining obstacle for the literal target B**: `ContourShiftReal` (equivalently
   `ContourShiftMult` together with `SimpleNontrivialZeros`) is not proved here; it is
   member m2's contour-shift direction.  Moreover literal `ExplicitFormula31` sums over
   **distinct** zeros (`Set.Finite.toFinset`), while residues count multiplicities, so the
   literal statement forces all nontrivial zeros to be simple — an open problem (m3's
   audit `simple_zeros_of_explicitFormula31_of_mult_of_RH`).  The multiplicity-corrected
   statement `ExplicitFormula31Mult` is the mathematically correct unconditional target.

## Files and main declarations

### `BallStripAgreement.lean` (direction d2, completed; namespace `WeilBallStrip`)

* `zeroSet_subset_stripSet {T} (hT : 0 ≤ T) : zeroSet T ⊆ stripSet T`.
* `norm_stripSub_ball_le` (quantitative, `T ≥ 2`):
  `‖∑_{stripSet T} Phi g ρ - ∑_{zeroSet T} Phi g ρ‖ ≤ 16 Cf C0 log T / T`.
* `ballStripAgreement_of_zeroCounting : ZeroCountingBound → BallStripAgreement`.
* `explicitFormula31_of_zeroCounting_of_hypotheses` and
  `explicitFormula_of_zeroCounting_of_hypotheses` (original 4-hypothesis interface).

### `CritLineRe.lean` (direction d9; namespace `WeilCritLineRe`)

* `critLineRePartial (g) (T) : ℝ := (1/(2π)) ∫ t in (-T)..T, Re((-ζ'/ζ)(1/2+it) Φ_g(1/2+it))`.
* `abs_re_digamma_le : |Re ψ(1/4 + i t/2)| ≤ 201 (1+t²)` (via copied
  `GaussDigammaProof.lean`: `GaussProof.digamma_re_eq_archK_integral` + elementary
  kernel bound `|archK t x| ≤ 100(1+t²)e^{-x/2}`).
* `integrable_fhat_norm_pow2_weil : Integrable (fun t => (1+t²) ‖fhat g (t:ℂ)‖)`.
* **`tendsto_two_mul_critLineRePartial {g} (hg : EvenRealTest g) :
    Tendsto (fun T => 2 * critLineRePartial g T) atTop (𝓝 (archIntegral g))`**.

### `MultBasic.lean`, `BallStripMult.lean`, `MultOneSub.lean`

* `SimpleNontrivialZeros := ∀ ρ, NontrivialZero ρ → analyticOrderNatAt ζ ρ = 1`.
* `zeroMult ρ := (analyticOrderNatAt ζ ρ : ℂ)`.
* `MultZeroCountingBound` (multiplicity-weighted zero count `O(T log T)`).
* `BoundedZeroMultiplicity := ∃ M > 0, ∀ ρ, NontrivialZero ρ → analyticOrderNatAt ζ ρ ≤ M`
  and `multZeroCountingBound_of_zeroCounting_of_boundedMult` (an alternative to simplicity
  for passing from the ordinary zero count to the multiplicity-weighted one).
* `BallStripAgreementMult` and
  `norm_stripSub_ball_mult_le`, `ballStripAgreementMult_of_multZeroCounting`,
  `multZeroCountingBound_of_zeroCounting_of_simple`,
  `ballStripAgreementMult_of_zeroCounting_of_simple`.
* `analyticOrderNatAt_riemannZeta_one_sub : NontrivialZero ρ → analyticOrderNatAt ζ (1−ρ) = analyticOrderNatAt ζ ρ`.
* `sum_strip_weighted_mult : ∑_{stripSet T} zeroMult ρ * zeroWeight ρ * Φ g ρ =
    (1/2) ∑_{stripSet T} zeroMult ρ * Φ g ρ`.

### `CorrectedReduction.lean` and `CorrectedReductionMult.lean`

* `ContourShiftReal` (unweighted, real-part critical line) and all reductions listed above.
* `ContourShiftMult` (multiplicity-corrected) and
  `explicitFormula31Mult_of_mellinPerron_contourMult_ballStripMult`,
  `explicitFormula31Mult_of_multZeroCounting_contourMult`,
  `explicitFormula31Mult_of_zeroCounting_contourMult_simple`,
  `explicitFormula31_of_mult_of_simple`, `explicitFormula31Mult_iff`.
* Definitions `zeroSide31Mult`, `zeroSideMult`, `ExplicitFormula31Mult`,
  `ExplicitFormulaMult`, and `explicitFormula31Mult_iff : ExplicitFormula31Mult ↔ ExplicitFormulaMult`.

### `MellinPerron.lean`

Member m7's unconditional proof `WeilMP.mellinPerron : WeilContour.MellinPerron`
(copied verbatim from `.ultramath/smxv8777k/m7/MellinPerron.lean`; axioms clean).
Used to discharge `MellinPerron` in the reductions.

### Target A integration (`GrowthTest.lean`, `TopInt.lean`, `LambdaBound.lean`, `ZeroStructure.lean`, `XiBasic.lean`, `XiGrowth.lean`, `TargetA.lean`)

Copied from member m6.  `XiGrowth.lean` proves
`XiBasic.exists_completedRiemannZeta₀_bound` and `XiBasic.exists_xi_bound` (growth of the
completed zeta and of the entire xi function `ξ(s) = (s(s−1)Λ₀(s)+1)/2`).
`TargetA.lean` proves:
* `TargetA.xi_eq_zero_iff_nontrivialZero`,
* `TargetA.one_le_divisor_xi`,
* **`TargetA.zeroCountingBound : WeilZeroConv.ZeroCountingBound`** (Jensen
  `AnalyticOnNhd.sum_divisor_le` with `r=T`, `R=2T`, `M=exp(C0(2T+3)log(2T+3))`),
* `TargetA.weilConvergence : WeilEF.WeilConvergence`.

### `FinalAssembly.lean`

* `zeroCountingBound_unconditional : WeilZeroConv.ZeroCountingBound`
* `weilConvergence_unconditional : WeilEF.WeilConvergence`
* `ballStripAgreement_unconditional : WeilContour.BallStripAgreement`
* `explicitFormula31_of_contourReal : ContourShiftReal → WeilEF.ExplicitFormula31`
* `explicitFormula_of_contourReal : ContourShiftReal → WeilEF.ExplicitFormula`
* `explicitFormula31_of_contourMult_simple : SimpleNontrivialZeros → ContourShiftMult → WeilEF.ExplicitFormula31`
* `explicitFormula_of_contourMult_simple`
* `explicitFormula31Mult_of_contourMult_simple : SimpleNontrivialZeros → ContourShiftMult → ExplicitFormula31Mult`
* `explicitFormulaMult_of_contourMult_simple`
* `explicitFormula31Mult_of_contourMult_of_boundedMult :
    BoundedZeroMultiplicity → ContourShiftMult → ExplicitFormula31Mult` (and `explicitFormulaMult_of_contourMult_of_boundedMult`)

## Exact remaining hypotheses (Target B)

1. `WeilCritLineRe.ContourShiftReal` (corrected contour shift with the real-part
   critical-line term).  Statement in `CorrectedReduction.lean`:
   ```
   def ContourShiftReal : Prop :=
     ∀ g : ℝ → ℝ, EvenRealTest g → ∀ c : ℝ, 1 < c →
       Tendsto (fun T : ℝ =>
         lineIntegralTrunc g c T
           - (Phi g 1 - ∑ ρ ∈ stripSet T, zeroWeight ρ * Phi g ρ)
           - (critLineRePartial g T : ℂ)) atTop (𝓝 0)
   ```
   With this hypothesis, `explicitFormula31_of_contourReal` gives literal
   `WeilEF.ExplicitFormula31`.

2. Alternatively, `WeilCritLineRe.ContourShiftMult` (multiplicity-weighted strip sum)
   together with `WeilCritLineRe.SimpleNontrivialZeros` gives literal `ExplicitFormula31`
   via `explicitFormula31_of_contourMult_simple`; `ContourShiftMult` alone gives the
   multiplicity-corrected `ExplicitFormula31Mult` via
   `explicitFormula31Mult_of_multZeroCounting_contourMult` if the multiplicity-weighted
   zero count `MultZeroCountingBound` is supplied (it follows from `ZeroCountingBound` +
   simplicity by `multZeroCountingBound_of_zeroCounting_of_simple`, or from
   `ZeroCountingBound` + a uniform multiplicity bound `BoundedZeroMultiplicity` by
   `multZeroCountingBound_of_zeroCounting_of_boundedMult`).

3. **Why the original leftovers hypotheses cannot be used literally** (found by
   m2/m3/m8 and confirmed here):
   * `WeilContour.CritLineIntegrable` is false whenever a critical-line zero `ρ=1/2+iγ`
     has `Φ_g(ρ) ≠ 0` (the integrand has `~ m/|t−γ|` modulus); and since Mathlib's
     `MeasureTheory.integral_undef` sets non-integrable integrals to `0`, the literal
     complex `critLinePartial g T` vanishes for large `T`, so the literal
     `ContourShiftStrip` is false too.  The correct object is `critLineRePartial`,
     whose identity is proved unconditionally here.
   * `zeroSet` is a `Finset` of distinct zeros; the residue theorem gives multiplicities
     `m_ρ`, so literal `ExplicitFormula31` forces all zeros simple (unproved; m3's
     `simple_zeros_of_explicitFormula31_of_mult_of_RH`).  Our multiplicity-corrected
     definitions and `explicitFormula31Mult_iff` make this exact.

## Mathlib grep findings (verified in `/opt/mathlib`)

* **Present:** Jensen formula/inequality:
  `AnalyticOnNhd.circleAverage_log_norm` (`Analysis/Complex/JensenFormula.lean:377`) and
  `AnalyticOnNhd.sum_divisor_le` (`:391`), `AnalyticOnNhd.divisor_apply`,
  `AnalyticOnNhd.divisor_nonneg`, `MeromorphicOn.divisor_support_finite_of_subset`.
* **Present:** Fourier inversion (`Analysis/Fourier/Inversion.lean`), Schwartz decay
  `SchwartzMap.integrable_pow_mul`, gamma differentiability/nonvanishing
  (`Complex.differentiableAt_Gamma`, `Complex.Gamma_ne_zero_of_re_pos`),
  `riemannZeta_ne_zero_of_one_le_re` (`NumberTheory/LSeries/Nonvanishing.lean:411`),
  von Mangoldt L-series identity
  `LSeries_vonMangoldt_eq_deriv_riemannZeta_div` (`NumberTheory/LSeries/Dirichlet.lean:436`).
* **Absent:** any ready-made growth bound for `ζ`, `completedRiemannZeta`,
  `completedRiemannZeta₀` in the critical strip or on circles (we used m6's
  `XiBasic.exists_xi_bound`, itself derived from the Mellin representation of
  `completedRiemannZeta₀`); any residue theorem/argument principle/winding number
  (m2 built a rectangle residue theorem in `.ultramath/smxv8777k/m2/RectResidue.lean`);
  any Gauss digamma representation (supplied by copied `GaussDigammaProof.lean`).
* **`integral_undef`:** `MeasureTheory.integral_undef` (`Integral/Bochner/Basic.lean:202`)
  sets the Bochner integral of a non-integrable function to `0`; this is why the literal
  complex `critLinePartial` is not the right critical-line object.

## Axioms

`Axioms.lean` prints all 41 theorems listed above; every line is
`[propext, Classical.choice, Quot.sound]` (in files that `open Classical`,
`Classical.choice` prints as `choice`).  No `sorry`/`admit`/`native_decide`/`axiom`.

## Rebuild

From `.ultramath/smxv8777k/m4/`:

```bash
export LEAN_PATH="$PWD:$LEAN_PATH"
lean -o WeilEFBase.olean WeilEFBase.lean
lean -o Contour.olean Contour.lean
lean -o WeilZeroConv.olean WeilZeroConv.lean
lean -o ZeroCounting.olean ZeroCounting.lean
lean -o BallStripAgreement.olean BallStripAgreement.lean
lean -o GaussDigammaProof.olean GaussDigammaProof.lean
lean -o CritLineRe.olean CritLineRe.lean
lean -o MellinPerron.olean MellinPerron.lean
lean -o MultBasic.olean MultBasic.lean
lean -o BallStripMult.olean BallStripMult.lean
lean -o MultOneSub.olean MultOneSub.lean
lean -o CorrectedReduction.olean CorrectedReduction.lean
lean -o CorrectedReductionMult.olean CorrectedReductionMult.lean
lean -o GrowthTest.olean GrowthTest.lean
lean -o TopInt.olean TopInt.lean
lean -o LambdaBound.olean LambdaBound.lean
lean -o ZeroStructure.olean ZeroStructure.lean
lean -o XiBasic.olean XiBasic.lean
lean -o XiGrowth.olean XiGrowth.lean
lean -o TargetA.olean TargetA.lean
lean -o FinalAssembly.olean FinalAssembly.lean
lean Axioms.lean
```
