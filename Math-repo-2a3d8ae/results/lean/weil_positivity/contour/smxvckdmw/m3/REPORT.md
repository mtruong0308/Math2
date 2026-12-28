# REPORT — member m3 (direction d8: no-go / sharpness / minimal hypothesis)

## Verdict

The literal pointwise strip bound `WeilCritLineRe.HorizontalGrowthBoundStrip` is **false**
whenever `ζ` has a nontrivial zero in `1/2 ≤ Re s ≤ c` at height `|Im ρ| ≥ 2` (Section 3.2;
an arbitrary candidate `C T^A` is violated at non-exceptional heights `T → |Im ρ|`).
The corrected, true formulation is a polynomial bound at *good heights* (separated from all
zero ordinates), and this formulation suffices:

```
GoodHeight (T : ℝ) : Prop :=
  ∀ ρ : ℂ, WeilEF.NontrivialZero ρ → 1 / T ^ 2 ≤ |T - (|ρ.im|)|

GoodHeightGrowthBound : Prop :=
  ∀ c : ℝ, 1 < c → ∃ C : ℝ, 0 ≤ C ∧ ∃ A : ℝ,
    ∀ T : ℝ, 2 ≤ T → GoodHeight T → ∀ σ : ℝ, 1 / 2 ≤ σ → σ ≤ c →
      ‖logDeriv riemannZeta ((σ : ℂ) + (T : ℂ) * I)‖ ≤ C * T ^ A ∧
      ‖logDeriv riemannZeta ((σ : ℂ) + ((-T : ℝ) : ℂ) * I)‖ ≤ C * T ^ A
```

`GoodHeightGrowthBound → ContourShiftMult` is proved in `GoodHeightReduction.lean`
(adapted from the swarm's posted finding f3 of direction d1, `m7/GoodHeight.lean`, with the
unused `hG` argument of `contourErrMult_re_eq_neg_hcorr` removed in `NoHSignature.lean`).

The remaining analytic input is named exactly as `WeilSharp.PartialFractionBound`
(Titchmarsh, *Theory of the Riemann Zeta-Function*, Theorem 3.11: the multiplicity-weighted
partial-fraction expansion `ζ'/ζ(s) = Σ_{|Im ρ−T|≤1} m_ρ/(s−ρ) + O((log T)^B)`), which is
true but absent from Mathlib (it requires Hadamard factorization of the completed zeta
function).  `TitchmarshBridge.lean` proves

```
PartialFractionBound → GoodHeightGrowthBound → ContourShiftMult
                                                    → ExplicitFormula31Mult
```

using the repo's unconditional multiplicity-weighted Riemann–von Mangoldt zero count
(`WeilCritLineRe.multZeroCountingBound_unconditional`).  No `sorry`, `admit`,
`native_decide`, or custom `axiom` occurs in any file of this directory.

Two additional sharpness/no-go results delimit what a proof can use:

* **No-go for soft methods** (`NoGo.lean`): holomorphy, zero-freeness, polynomial upper
  growth `‖f s‖ ≤ C (1+|Im s|)^B` on the strip and a positive finite boundary limit
  `‖f(c+it)‖ → λ > 0` do **not** imply any polynomial bound on `f'/f`.  For every
  candidate `C', A` the explicit zero-free function
  `f(s) = λ · exp(−K/(s + 1/2 − iT₀))` (with `K = max 0 (C' T₀^A) + 1`, `T₀ = 2`)
  satisfies all soft hypotheses and violates the bound at `T = 2, σ = 1/2`.
  Thus arithmetic information about the zeros is genuinely indispensable.
* **Separation is necessary** (`Sharpness.lean`): near any zero ordinate `|Im ρ|`, at
  non-exceptional heights `T` with `|T − |Im ρ|| < δ` one has `‖ζ'/ζ(ρ.re + iT)‖ > C T^A`
  for every `C, A`; any height predicate accumulating at a zero ordinate from above
  carries no polynomial bound.

## Files

| file | contents |
|---|---|
| `NoGo.lean` | `WeilNoGo.SoftStripBound`, `WeilNoGo.not_softStripBound` (Mathlib only). |
| `Sharpness.lean` | blow-up of `ζ'/ζ` at zeros (adapted from finding f1 of d2, `m4/Refute.lean`), `ZeroInStrip`, `GoodHeight`, `GoodHeightGrowthBound`, `horizontalGrowthBoundStrip_imp_goodHeightGrowthBound`, `exists_bad_height_near_zero`, `no_poly_bound_of_predicate_accumulates`, `not_horizontalGrowthBoundStrip_of_zeroInStrip`, `not_pointwise_poly_bound_of_zeroInStrip`. |
| `NoHSignature.lean` | `WeilCritLineRe.contourErrMult_re_eq_neg_hcorr_noHSig` (copy of `contourErrMult_re_eq_neg_hcorr` with the unused hypothesis `HorizontalGrowthBoundStrip` dropped). |
| `GoodHeightReduction.lean` | adaptation of `m7/GoodHeight.lean` (finding f3): `WeilCritLineRe.GoodHeight`, `GoodHeightGrowthBound`, density of good heights, `contourShiftMult_of_goodHeightGrowthBound`, `explicitFormula31Mult_of_goodHeightGrowthBound`, `contourShiftReal_of_goodHeightGrowthBound_and_simple`, `explicitFormula31_of_goodHeightGrowthBound_simple`. |
| `TitchmarshBridge.lean` | `WeilSharp.PartialFractionBound`, `goodHeightGrowthBound_of_partialFractionBound`, `contourShiftMult_of_partialFractionBound`, `explicitFormula31Mult_of_partialFractionBound`, `explicitFormula31_of_partialFractionBound_simple`, helper `abs_sub_abs_le_abs_sub_of_nonneg`. |
| `Main.lean` | `WeilSharp.goodHeightGrowthBound_iff`, `contourShiftMult_of_goodHeight`, `explicitFormula31Mult_of_goodHeight`, `contourShiftReal_of_goodHeight_and_simple`, `explicitFormula31_of_goodHeight_and_simple`. |
| `Axioms.lean`, `Axioms.out` | `#print axioms` checks (all ⊆ `[propext, Classical.choice, Quot.sound]`). |
| `build.sh` | full rebuild script. |

The remaining `.lean` files in this directory are verbatim copies of the read-only repo
sources `results/lean/weil_positivity/contour/smxva4tu4/m2/*.lean` (the build list of
`m2/build.sh`) plus `smxva4tu4/m4/FourierDecay.lean` and
`smxva4tu4/m4/HorizontalEdge.lean`; they provide the canonical types
`WeilCritLineRe.ContourShiftMult`, `WeilCritLineRe.ExplicitFormula31Mult`,
`WeilContour.*`, `WeilEF.*`.

## Theorems proved (exact statements)

### `NoGo.lean` (no arithmetic hypotheses)

```lean
def SoftStripBound : Prop :=
  ∀ (c B C : ℝ), 1 < c → 0 < B → 0 < C →
    ∃ C' A : ℝ, ∀ f : ℂ → ℂ,
      (∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ c → DifferentiableAt ℂ f s) →
      (∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ c → f s ≠ 0) →
      (∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ c → ‖f s‖ ≤ C * (1 + |s.im|) ^ B) →
      (∃ lam : ℝ, 0 < lam ∧
        Tendsto (fun t : ℝ => ‖f ((c : ℂ) + (t : ℂ) * Complex.I)‖) atTop (𝓝 lam)) →
      ∀ T : ℝ, 2 ≤ T → ∀ σ : ℝ, 1 / 2 ≤ σ → σ ≤ c →
        ‖(deriv f ((σ : ℂ) + (T : ℂ) * Complex.I)) /
          (f ((σ : ℂ) + (T : ℂ) * Complex.I))‖ ≤ C' * T ^ A

theorem not_softStripBound : ¬ SoftStripBound
```

Supporting lemmas (all in `NoGo.lean`): `center`, `counterF`,
`sub_center_re`, `sub_center_ne_zero`, `exponent_re`, `exponent_re_nonpos`,
`counterF_ne_zero`, `differentiableAt_counterF`, `hasDerivAt_counterF`,
`deriv_counterF`, `norm_counterF_le`, `tendsto_norm_counterF_boundary`.

### `Sharpness.lean`

Blow-up lemmas adapted from `m4/Refute.lean` (finding f1 of d2):
`tendsto_norm_logDeriv_at_analytic_zero`,
`analyticOrderAt_riemannZeta_ne_top`,
`tendsto_norm_logDeriv_riemannZeta_at_nontrivialZero`.

New definitions and theorems:

```lean
def ZeroInStrip (c : ℝ) : Prop :=
  ∃ ρ : ℂ, WeilEF.NontrivialZero ρ ∧ 1 / 2 ≤ ρ.re ∧ ρ.re ≤ c ∧ 2 ≤ |ρ.im|

def GoodHeight (T : ℝ) : Prop :=
  ∀ ρ : ℂ, WeilEF.NontrivialZero ρ → 1 / T ^ 2 ≤ |T - (|ρ.im|)|

def GoodHeightGrowthBound : Prop :=
  ∀ c : ℝ, 1 < c → ∃ C : ℝ, 0 ≤ C ∧ ∃ A : ℝ,
    ∀ T : ℝ, 2 ≤ T → GoodHeight T → ∀ σ : ℝ, 1 / 2 ≤ σ → σ ≤ c →
      ‖logDeriv riemannZeta ((σ : ℂ) + (T : ℂ) * I)‖ ≤ C * T ^ A ∧
      ‖logDeriv riemannZeta ((σ : ℂ) + ((-T : ℝ) : ℂ) * I)‖ ≤ C * T ^ A

lemma goodHeight_imp_not_exceptional {T : ℝ} (hT : 2 ≤ T) (h : GoodHeight T) :
    ¬ WeilHeight.ExceptionalHeight T

theorem horizontalGrowthBoundStrip_imp_goodHeightGrowthBound
    (h : WeilCritLineRe.HorizontalGrowthBoundStrip) : GoodHeightGrowthBound

lemma tendsto_vertical_logDeriv_at_nontrivialZero {ρ : ℂ}
    (hρ : WeilEF.NontrivialZero ρ) (hγ2 : 2 ≤ |ρ.im|) :
    Tendsto (fun T : ℝ => ‖logDeriv riemannZeta ((ρ.re : ℂ) + (T : ℂ) * Complex.I)‖)
      (𝓝[≠] |ρ.im|) atTop

lemma vertical_eventually_gt {ρ : ℂ} (hρ : WeilEF.NontrivialZero ρ) (hγ2 : 2 ≤ |ρ.im|) (B : ℝ) :
    ∃ ε > 0, ∀ T : ℝ, |T - (|ρ.im|)| < ε → T ≠ |ρ.im| →
      B < ‖logDeriv riemannZeta ((ρ.re : ℂ) + (T : ℂ) * Complex.I)‖

lemma exists_near_zero_large_norm_nonexceptional {ρ : ℂ}
    (hρ : WeilEF.NontrivialZero ρ) (hγ2 : 2 ≤ |ρ.im|) (B δ : ℝ) (hδ : 0 < δ) :
    ∃ T : ℝ, |ρ.im| < T ∧ T < |ρ.im| + δ ∧ ¬ WeilHeight.ExceptionalHeight T ∧
      B < ‖logDeriv riemannZeta ((ρ.re : ℂ) + (T : ℂ) * Complex.I)‖

theorem exists_bad_height_near_zero {ρ : ℂ} (hρ : WeilEF.NontrivialZero ρ) {c : ℝ}
    (hre1 : 1 / 2 ≤ ρ.re) (hre2 : ρ.re ≤ c) (hγ2 : 2 ≤ |ρ.im|)
    (C A δ : ℝ) (hδ : 0 < δ) :
    ∃ T σ : ℝ, 2 ≤ T ∧ 1 / 2 ≤ σ ∧ σ ≤ c ∧ |T - (|ρ.im|)| < δ ∧
      ¬ WeilHeight.ExceptionalHeight T ∧
      C * T ^ A < ‖logDeriv riemannZeta ((σ : ℂ) + (T : ℂ) * Complex.I)‖

theorem no_poly_bound_of_predicate_accumulates {ρ : ℂ} (hρ : WeilEF.NontrivialZero ρ)
    {c : ℝ} (hre1 : 1 / 2 ≤ ρ.re) (hre2 : ρ.re ≤ c) (hγ2 : 2 ≤ |ρ.im|) (P : ℝ → Prop)
    (hacc : ∀ δ > 0, ∃ T : ℝ, |ρ.im| < T ∧ T < |ρ.im| + δ ∧ P T) :
    ¬ ∃ C A : ℝ, ∀ T : ℝ, 2 ≤ T → P T → ∀ σ : ℝ, 1 / 2 ≤ σ → σ ≤ c →
      ‖logDeriv riemannZeta ((σ : ℂ) + (T : ℂ) * Complex.I)‖ ≤ C * T ^ A

theorem not_horizontalGrowthBoundStrip_of_zeroInStrip {c : ℝ} (hc : 1 < c)
    (hZ : ZeroInStrip c) : ¬ WeilCritLineRe.HorizontalGrowthBoundStrip

theorem not_pointwise_poly_bound_of_zeroInStrip {c : ℝ} (hZ : ZeroInStrip c) :
    ¬ (∃ C : ℝ, 0 ≤ C ∧ ∃ A : ℝ, ∀ T : ℝ, 2 ≤ T →
        ¬ WeilHeight.ExceptionalHeight T → ∀ σ : ℝ, 1 / 2 ≤ σ → σ ≤ c →
          ‖logDeriv riemannZeta ((σ : ℂ) + (T : ℂ) * Complex.I)‖ ≤ C * T ^ A)
```

### `NoHSignature.lean`, `GoodHeightReduction.lean`

```lean
lemma WeilCritLineRe.contourErrMult_re_eq_neg_hcorr_noHSig
    (hB : CriticalLineBoundaryLimit) {g : ℝ → ℝ} (hg : EvenRealTest g) {c : ℝ} (hc : 1 < c)
    {T : ℝ} (hT : 0 < T) (hTgood : ¬ WeilHeight.ExceptionalHeight T) :
    (WeilHeight.contourErrMult g c T).re = -(hcorrHalf g c T).re
```

Adapted from the posted `m7/GoodHeight.lean` (finding f3, direction d1):
`WeilCritLineRe.GoodHeight`, `WeilCritLineRe.GoodHeightGrowthBound`,
`goodHeight_imp_not_exceptional`, `log_le_two_sqrt`, `exists_goodHeight_near`,
`exists_goodHeight_near'`, `norm_horizontal_integral_le_pow`,
`exists_hcorrHalf_bound_goodheight`, `contourErrMult_asymptotic_lipschitz`,
`tendsto_zero_of_good_bound`, `tendsto_contourErrMult_of_goodHeightGrowthBound`, and

```lean
theorem WeilCritLineRe.contourShiftMult_of_goodHeightGrowthBound
    (hG : GoodHeightGrowthBound) : ContourShiftMult
theorem WeilCritLineRe.explicitFormula31Mult_of_goodHeightGrowthBound
    (hG : GoodHeightGrowthBound) : ExplicitFormula31Mult
theorem WeilCritLineRe.contourShiftReal_of_goodHeightGrowthBound_and_simple
    (hG : GoodHeightGrowthBound) (hS : SimpleNontrivialZeros) : ContourShiftReal
theorem WeilCritLineRe.explicitFormula31_of_goodHeightGrowthBound_simple
    (hG : GoodHeightGrowthBound) (hS : SimpleNontrivialZeros) : WeilEF.ExplicitFormula31
```

### `TitchmarshBridge.lean`

```lean
def WeilSharp.PartialFractionBound : Prop :=
  ∀ c : ℝ, 1 < c → ∃ B : ℝ, 0 ≤ B ∧ ∃ C : ℝ, 0 ≤ C ∧
    ∀ T : ℝ, 2 ≤ T → ∀ σ : ℝ, 1 / 2 ≤ σ → σ ≤ c →
      ‖logDeriv riemannZeta ((σ : ℂ) + (T : ℂ) * Complex.I) -
        ∑ ρ ∈ (WeilEF.zeroSet (T + 2)).filter (fun ρ => |ρ.im - T| ≤ 1),
          zeroMult ρ / (((σ : ℂ) + (T : ℂ) * Complex.I) - ρ)‖
        ≤ C * (Real.log (T + 2)) ^ B

theorem WeilSharp.goodHeightGrowthBound_of_partialFractionBound
    (hPF : PartialFractionBound) : WeilSharp.GoodHeightGrowthBound
theorem WeilSharp.contourShiftMult_of_partialFractionBound
    (hPF : PartialFractionBound) : WeilCritLineRe.ContourShiftMult
theorem WeilSharp.explicitFormula31Mult_of_partialFractionBound
    (hPF : PartialFractionBound) : WeilCritLineRe.ExplicitFormula31Mult
theorem WeilSharp.explicitFormula31_of_partialFractionBound_simple
    (hPF : PartialFractionBound) (hS : WeilCritLineRe.SimpleNontrivialZeros) :
      WeilEF.ExplicitFormula31
```

### `Main.lean`

```lean
theorem WeilSharp.goodHeightGrowthBound_iff :
    WeilSharp.GoodHeightGrowthBound ↔ WeilCritLineRe.GoodHeightGrowthBound
theorem WeilSharp.contourShiftMult_of_goodHeight
    (hG : WeilSharp.GoodHeightGrowthBound) : WeilCritLineRe.ContourShiftMult
theorem WeilSharp.explicitFormula31Mult_of_goodHeight
    (hG : WeilSharp.GoodHeightGrowthBound) : WeilCritLineRe.ExplicitFormula31Mult
theorem WeilSharp.contourShiftReal_of_goodHeight_and_simple
    (hG : WeilSharp.GoodHeightGrowthBound) (hS : WeilCritLineRe.SimpleNontrivialZeros) :
      WeilCritLineRe.ContourShiftReal
theorem WeilSharp.explicitFormula31_of_goodHeight_and_simple
    (hG : WeilSharp.GoodHeightGrowthBound) (hS : WeilCritLineRe.SimpleNontrivialZeros) :
      WeilEF.ExplicitFormula31
```

## Remaining hypotheses (exact statements)

1. `WeilSharp.PartialFractionBound` (above): Titchmarsh 3.11 / Hadamard partial fraction
   expansion of `ζ'/ζ`.  This is the precise missing arithmetic input; it implies
   `GoodHeightGrowthBound` (and hence `ContourShiftMult`, `ExplicitFormula31Mult`).
2. `WeilSharp.GoodHeightGrowthBound` = `WeilCritLineRe.GoodHeightGrowthBound` (above): the
   good-height polynomial growth bound.  It is true mathematically (from
   `PartialFractionBound` and the zero count, with e.g. exponent `A = B + 4`), and it is
   strictly weaker than the false literal `HorizontalGrowthBoundStrip`.
3. `WeilCritLineRe.SimpleNontrivialZeros := ∀ ρ, WeilEF.NontrivialZero ρ →
   analyticOrderNatAt riemannZeta ρ = 1` is needed only to deduce the distinct-zero form
   `WeilEF.ExplicitFormula31` from `ContourShiftMult`; the multiplicity form
   `ExplicitFormula31Mult` needs no simplicity assumption.
4. `WeilSharp.ZeroInStrip c` (above) occurs only as a hypothesis of the refutation and
   sharpness theorems; it is not needed for the positive reductions.  (Mathlib has no
   nontrivial-zero existence theorem, so this is a named hypothesis in those statements.)

## Axioms output (`Axioms.out`)

```
'WeilNoGo.not_softStripBound' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeilSharp.horizontalGrowthBoundStrip_imp_goodHeightGrowthBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'WeilSharp.exists_bad_height_near_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeilSharp.no_poly_bound_of_predicate_accumulates' depends on axioms: [propext, Classical.choice,
 Quot.sound]
'WeilSharp.not_horizontalGrowthBoundStrip_of_zeroInStrip' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'WeilSharp.not_pointwise_poly_bound_of_zeroInStrip' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'WeilCritLineRe.contourErrMult_re_eq_neg_hcorr_noHSig' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'WeilCritLineRe.contourShiftMult_of_goodHeightGrowthBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'WeilCritLineRe.explicitFormula31Mult_of_goodHeightGrowthBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'WeilCritLineRe.contourShiftReal_of_goodHeightGrowthBound_and_simple' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'WeilCritLineRe.explicitFormula31_of_goodHeightGrowthBound_simple' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'WeilSharp.goodHeightGrowthBound_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeilSharp.contourShiftMult_of_goodHeight' depends on axioms: [propext, Classical.choice,
 Quot.sound]
'WeilSharp.explicitFormula31Mult_of_goodHeight' depends on axioms: [propext, Classical.choice,
 Quot.sound]
'WeilSharp.contourShiftReal_of_goodHeight_and_simple' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'WeilSharp.explicitFormula31_of_goodHeight_and_simple' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'WeilSharp.goodHeightGrowthBound_of_partialFractionBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'WeilSharp.contourShiftMult_of_partialFractionBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'WeilSharp.explicitFormula31Mult_of_partialFractionBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'WeilSharp.explicitFormula31_of_partialFractionBound_simple' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

All lines are subsets of `[propext, Classical.choice, Quot.sound]`.

## Rebuild command

From this directory:

```bash
./build.sh
# equivalently, with LEAN_PATH="$PWD:$LEAN_PATH":
#   lean -o X.olean X.lean   for each file in build.sh order
#   lean Axioms.lean
```

A clean rebuild from an empty `.olean` directory was run and exits 0 (about 17 minutes).
Individual checks: `LEAN_PATH="$PWD:$LEAN_PATH" lean NoGo.lean`,
`... lean Sharpness.lean`, `... lean TitchmarshBridge.lean`, `... lean Main.lean`,
`... lean Axioms.lean`.
