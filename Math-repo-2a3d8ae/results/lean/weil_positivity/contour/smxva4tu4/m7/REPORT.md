# m7 (direction d8) — Reflection symmetry, reality, absolute convergence and the value form of the contour shift

## Outcome

`ContourShiftReal` and `ContourShiftMult` are **not proved unconditionally** in this
directory (that would prove Weil's explicit formula). What is proved is a complete
real-structure / absolute-convergence reduction:

* the complex targets are equivalent to their real-part forms, and the `Re s = c`
  line integral `lineIntegralTrunc g c T` and the weighted zero sums are **real for
  every `T`** (so no critical-line PV/imaginary-part analysis is needed for the target);
* the weighted zero series is **absolutely convergent unconditionally** (both in the
  distinct-zero and in the multiplicity-weighted form, using the unconditional zero
  counting `TargetA.zeroCountingBound` and `TargetA.exists_multiplicity_zeroCountingBound`);
* the target is **equivalent** to the value identity for that absolutely convergent
  series (`ZeroSumValueIdentity`), to its `1/2`-weighted symmetric form
  (`ContourShiftSym`), to its reflection-paired half-plane form
  (`ZeroSumValueIdentityHalfPlane`), and to the explicit formula `WeilEF.ExplicitFormula31`;
* the multiplicity defect series is absolutely convergent and defines `defectTsum`, with
  the exact relations between `ContourShiftReal`, `ContourShiftMult`, and the vanishing
  of the defect.

All files compile with `lean File.lean` (exit 0), contain no `sorry`, `admit`,
`native_decide` or `axiom`, and all 63 `#print axioms` entries in `Axioms.lean` are
subsets of `[propext, Classical.choice, Quot.sound]`.

## Files

My directory (`.ultramath/smxva4tu4/m7/`) contains:

* `RealStructure.lean` — all new results (1592 lines, namespace `WeilCritLineRe`);
* `Axioms.lean` — `#print axioms` checks of every main declaration;
* `build.sh` — builds the copied dependency `.olean` files and `RealStructure.olean`;
* copies (with `.olean`s) of the required read-only files from
  `results/lean/weil_positivity/contour/`:
  `WeilEFBase`, `WeilZeroConv`, `ZeroCounting`, `ZeroStructure`, `XiBasic`,
  `GrowthTest`, `TopInt`, `LambdaBound`, `XiGrowth`, `TargetA`, `TargetAMultiplicity`,
  `GaussDigammaProof`, `Contour`, `CritLineRe`, `MultBasic`, `MellinPerron`,
  `BallStripAgreement`, `BallStripMult`, `CorrectedReduction`, `FinalAssembly`,
  plus `MultOneSub.lean` (m4 copy), `CorrectedReductionMult.lean` (m4 copy),
  `Xi.lean` and `Summability.lean` (m5 draft copies).

## Rebuild command

```bash
cd .ultramath/smxva4tu4/m7
./build.sh                                        # builds dependency oleans
LEAN_PATH="$PWD:$LEAN_PATH" lean RealStructure.lean   # exit 0
LEAN_PATH="$PWD:$LEAN_PATH" lean Axioms.lean          # exit 0, 63 clean axiom checks
```

Lean 4.33.1 (`lean --version`: `Lean (version 4.33.1, x86_64-unknown-linux-gnu,
commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)`).

## Theorems proved (namespace `WeilCritLineRe`)

### 1. Reflection symmetry, conjugation invariance and reality

* `lineIntegralTrunc_integrand_conj` — for `EvenRealTest g`, `1 < c`, the integrand of
  `lineIntegralTrunc g c ·` conjugates to its reflection `t ↦ -t`.
* `lineIntegralTrunc_conj` — `starRingEnd ℂ (lineIntegralTrunc g c T) = lineIntegralTrunc g c T`.
* `lineIntegralTrunc_im_eq_zero` — `(lineIntegralTrunc g c T).im = 0`.
* `lineIntegralTrunc_eq_re` — `lineIntegralTrunc g c T = (lineIntegralTrunc g c T).re`.
* `stripSet_conj`, `zeroSet_conj` — conjugation invariance of the two zero truncations.
* `zeroWeight_conj`, `zeroWeight_conj_apply` — `zeroWeight` is conjugation invariant and real.
* `analyticOrderNatAt_riemannZeta_conj {ρ} (hρ : NontrivialZero ρ)` —
  `analyticOrderNatAt riemannZeta (starRingEnd ℂ ρ) = analyticOrderNatAt riemannZeta ρ`.
* `zeroMult_conj`, `zeroMult_conj_apply` — same for `zeroMult`.
* `sum_strip_weighted_conj`, `sum_strip_weighted_mult_conj`,
  `sum_zeroSet_conj`, `sum_zeroSet_zeroMult_conj` — the corresponding zero sums are real.
* `Phi_one_conj`, `Phi_zero_conj` — `Φ_g(1)` and `Φ_g(0)` are real.
* `realContourDefect`, `multContourDefect` (definitions), `realContourDefect_conj`,
  `multContourDefect_conj`, `realContourDefect_im_eq_zero`, `multContourDefect_im_eq_zero`
  — the contour defects are real for every `T`.
* `contourShiftReal_iff_re` — `ContourShiftReal ↔` the real parts of the defect tend to `0`.
* `contourShiftMult_iff_re` — same for `ContourShiftMult`.

### 2. Symmetric (`1/2`-weighted) formulations

* `symContourDefect`, `symMultContourDefect`, `ContourShiftSym`, `ContourShiftSymMult`
  (definitions; the strip sum is weighted by `1/2` on every zero).
* `symContourDefect_eq`, `symMultContourDefect_eq` — equal to the original defects by
  `sum_strip_weighted` / `sum_strip_weighted_mult`.
* `contourShiftReal_iff_sym : ContourShiftReal ↔ ContourShiftSym`.
* `contourShiftMult_iff_sym : ContourShiftMult ↔ ContourShiftSymMult`.
* `symContourDefect_conj`, `symMultContourDefect_conj` — reality of the symmetric defects.

### 3. Absolute convergence of the zero series (unconditional)

* `mult_shell_sum_le`, `mult_zeroSet_pow_le`, `mult_zeroSet_inv_le` — dyadic bounds for
  `∑_{ρ ∈ zeroSet T} analyticOrderNatAt riemannZeta ρ / (1 + ‖ρ‖²)` from
  `MultZeroCountingBound` (unconditional via `FinalAssembly.multZeroCountingBound_unconditional`).
* `summable_mult_weight_zeroSet` — summability of the multiplicity weight
  `m_ρ / (1 + ‖ρ‖²)` over the nontrivial zeros.
* `summable_zero_Phi_mult` — **unconditional absolute summability** of
  `fun ρ => if NontrivialZero ρ then zeroMult ρ * Phi g ρ else 0` for every `EvenRealTest g`.
* `tendsto_sum_zeroSet_Phi`, `tendsto_sum_zeroSet_Phi_mult` — ball-truncated zero sums
  converge to the corresponding `tsum` (using `WeilHadamard.summable_zero_Phi` for the
  distinct-zero case and `summable_zero_Phi_mult` for the multiplicity case).
* `tendsto_sum_stripSet_Phi`, `tendsto_sum_stripSet_Phi_mult` — strip-truncated sums
  converge to the same `tsum` (using unconditional ball/strip agreement).
* `zeroTsum`, `zeroTsumMult`, `explicitTarget` (definitions:
  `zeroTsum g = ∑' ρ, if NontrivialZero ρ then Phi g ρ else 0`,
  `zeroTsumMult g = ∑' ρ, if NontrivialZero ρ then zeroMult ρ * Phi g ρ else 0`,
  `explicitTarget g = 2 * Phi g 1 - ((primeSumGen g - archIntegral g : ℝ) : ℂ)`).

### 4. The value identity forms of the target

* `contourShiftReal_iff_zeroTsum_eq :
  ContourShiftReal ↔ ∀ g, EvenRealTest g → zeroTsum g = explicitTarget g`.
* `contourShiftMult_iff_zeroTsumMult_eq :
  ContourShiftMult ↔ ∀ g, EvenRealTest g → zeroTsumMult g = explicitTarget g`.
* `zeroSumValueIdentity`, `zeroSumValueIdentityMult` (named missing identities),
  `contourShiftReal_of_zeroSumValueIdentity`,
  `zeroSumValueIdentity_of_contourShiftReal`,
  `contourShiftMult_of_zeroSumValueIdentityMult`,
  `zeroSumValueIdentityMult_of_contourShiftMult`,
  `zeroSumValueIdentity_iff_contourShiftReal`,
  `zeroSumValueIdentityMult_iff_contourShiftMult`.
* `zeroSumValueIdentity_iff_explicitFormula31 :
  ZeroSumValueIdentity ↔ WeilEF.ExplicitFormula31`.
* `zeroSumValueIdentityMult_iff_explicitFormula31Mult :
  ZeroSumValueIdentityMult ↔ ExplicitFormula31Mult`.

### 5. Reality of the explicit formula and the multiplicity defect series

* `zeroSide31_conj`, `zeroSide31Mult_conj` — the explicit-formula zero sides are real.
* `explicitFormula31_iff_re`, `explicitFormula31Mult_iff_re` — both explicit formulas are
  equivalent to their real-part form.
* `defectTsum g := ∑' ρ, if NontrivialZero ρ then (zeroMult ρ - 1) * Phi g ρ else 0`.
* `summable_zero_Phi_defect` — the defect series is absolutely summable.
* `defectTsum_eq_sub : defectTsum g = zeroTsumMult g - zeroTsum g`.
* `zeroTsum_conj`, `zeroTsumMult_conj`, `defectTsum_conj` — reality of these series.
* `contourShiftMult_iff_of_contourShiftReal :
  ContourShiftReal → (ContourShiftMult ↔ ∀ g, EvenRealTest g → defectTsum g = 0)`.
* `contourShiftReal_iff_of_contourShiftMult :
  ContourShiftMult → (ContourShiftReal ↔ ∀ g, EvenRealTest g → defectTsum g = 0)`.
* `contourShiftReal_and_mult_iff :
  (ContourShiftReal ∧ ContourShiftMult) ↔
    (ContourShiftReal ∧ ∀ g, EvenRealTest g → defectTsum g = 0)`.

### 6. Reflection pairing and half-plane forms

* `tsum_reflection_pair` — for an absolutely summable `f` supported on nontrivial zeros
  and invariant under `ρ ↦ 1 - ρ`,
  `∑' ρ, f ρ = 2 * ∑'_{Re ρ > 1/2} f ρ + ∑'_{Re ρ = 1/2} f ρ`.
* `zeroTsumRight`, `zeroTsumCrit` (definitions).
* `zeroTsum_eq_reflection :
  zeroTsum g = 2 * zeroTsumRight g + zeroTsumCrit g`.
* `zeroTsumMult_eq_reflection` — the multiplicity-weighted analogue.
* `contourShiftReal_iff_halfPlane :
  ContourShiftReal ↔ ∀ g hg,
    zeroTsumRight g + (1/2) * zeroTsumCrit g = (1/2) * explicitTarget g`.
* `zeroTsumMultRight`, `zeroTsumMultCrit`,
  `contourShiftMult_iff_halfPlaneMult` — multiplicity-weighted analogue.

### 7. Weighted `tsum` forms (the actual truncated sums)

* `zeroTsumWeighted g := ∑' ρ, if NontrivialZero ρ then zeroWeight ρ * Phi g ρ else 0`.
* `zeroTsumWeightedMult g := ∑' ρ, if NontrivialZero ρ then zeroMult ρ * zeroWeight ρ * Phi g ρ else 0`.
* `norm_zeroWeight_le_one`, `summable_zero_Phi_weighted`,
  `summable_zero_Phi_weightedMult` — these weighted series are absolutely summable.
* `summable_zero_Phi_right`, `summable_zero_Phi_crit`,
  `summable_zero_Phi_right_mult`, `summable_zero_Phi_crit_mult` — the half-plane and
  critical-line pieces are absolutely summable.
* `zeroTsumWeighted_eq_reflection :
  zeroTsumWeighted g = zeroTsumRight g + (1/2) * zeroTsumCrit g`.
* `zeroTsumWeightedMult_eq_reflection` — multiplicity-weighted analogue.
* `contourShiftReal_iff_weightedTsum :
  ContourShiftReal ↔ ∀ g hg, zeroTsumWeighted g = (1/2) * explicitTarget g`.
* `contourShiftMult_iff_weightedTsumMult :
  ContourShiftMult ↔ ∀ g hg, zeroTsumWeightedMult g = (1/2) * explicitTarget g`.

## Exact remaining hypotheses

The only missing mathematical input in this file is the value of the absolutely
convergent zero series (equivalently Weil's explicit formula):

```lean
def ZeroSumValueIdentity : Prop :=
  ∀ g : ℝ → ℝ, EvenRealTest g → zeroTsum g = explicitTarget g

def ZeroSumValueIdentityMult : Prop :=
  ∀ g : ℝ → ℝ, EvenRealTest g → zeroTsumMult g = explicitTarget g

def ZeroSumValueIdentityHalfPlane : Prop :=
  ∀ g : ℝ → ℝ, EvenRealTest g →
    zeroTsumRight g + (1 / 2) * zeroTsumCrit g = (1 / 2) * explicitTarget g
```

and the original targets

```lean
WeilCritLineRe.ContourShiftReal   -- equivalent to ZeroSumValueIdentity
WeilCritLineRe.ContourShiftMult   -- equivalent to ZeroSumValueIdentityMult
WeilEF.ExplicitFormula31          -- equivalent to ZeroSumValueIdentity
WeilCritLineRe.ExplicitFormula31Mult -- equivalent to ZeroSumValueIdentityMult
```

were **not** proved unconditionally. No other hypotheses are used: every dependency
outside my directory is either a proved theorem in the folded files (`WeilMP.mellinPerron`,
`WeilCritLineRe.tendsto_two_mul_critLineRePartial`, `TargetA.zeroCountingBound`,
`TargetA.exists_multiplicity_zeroCountingBound`,
`WeilBallStrip.ballStripAgreement_of_zeroCounting`, `FinalAssembly.*`,
`WeilHadamard.summable_zero_Phi`, `WeilHadamard.tendsto_sum_zeroSet_of_summable`,
`WeilCritLineRe.sum_strip_weighted`, `WeilCritLineRe.sum_strip_weighted_mult`) or one of
the named propositions above.

## Axioms

`Axioms.lean` prints `#print axioms` for 63 declarations. Every line has the form

```
'WeilCritLineRe.<name>' depends on axioms: [propext, Classical.choice, Quot.sound]
```

with no other axioms (verified by parsing the output; no `sorryAx`).

## Honest scope note

This direction (`d8`) was the reflection-symmetry / real-structure reduction. The
substantive new facts are: (i) reality of `lineIntegralTrunc`, the zero sums and the
contour defects for every finite `T`; (ii) conjugation invariance of zero multiplicity;
(iii) unconditional absolute convergence of the multiplicity-weighted zero series from
the multiplicity zero-counting bound; (iv) the exact equivalence of the contour shifts
with the value identities for those absolutely convergent series, their `1/2`-weighted,
half-plane, and reflection-paired forms; (v) the defect series relation. The evaluation
of the zero series itself (Weil's explicit formula) remains open and is the named
missing identity.
