# Member m6 (direction d7) — REPORT

## Outcome

All files in this directory compile with `lean -o X.olean X.lean` (exit 0) against Lean 4.33.1
and Mathlib, contain no `sorry`/`admit`/`native_decide`/`axiom`, and every `#print axioms`
output is contained in `[propext, Classical.choice, Quot.sound]`.

The work has four parts:

1. **The 3-4-1 inequality** `WeilZeroFree.three_four_one` (file `ThreeFourOne.lean`), its
   half-plane consequence `re_logDeriv_le_neg_logDeriv_re`, and the Dirichlet-sum bound
   `norm_logDeriv_le_sum`.
2. **An unconditional polynomial bound on the right sub-strip** (file `RightStrip.lean`):
   `WeilZeroFree.tsum_w_le` and `WeilZeroFree.norm_logDeriv_le_right`
   (`‖ζ'/ζ(σ+iT)‖ ≤ 32(log 4+4) T^{1/2}` for `T ≥ 2`, `σ ≥ 1 + 1/(2 log T)`).
3. **A corrected, *integrated* formulation and its reduction to the contour shift**
   (file `IntegratedReduction.lean`): `WeilZeroFree.LeftHorizontalEdgeVanishing` implies
   `WeilCritLineRe.ContourShiftMult` (and hence `ExplicitFormula31Mult`, `ContourShiftReal`,
   `ExplicitFormula31`).  The pointwise restricted-strip version
   `WeilCritLineRe.LeftStripGrowthBound` is also shown to imply `ContourShiftMult` through
   the existing `m2/BoundaryFromM8` reduction (using `RightStrip.lean` for the right part).
4. **The conditional de la Vallée Poussin zero-free region** (file `ZeroFreeConditional.lean`):
   formal proof of the classical 3-4-1 deduction of `Re s > 1 - c/log T` from the two
   standard linear-polylogarithmic hypotheses `HalfPlaneLogDerivLinear` and
   `LocalRegularLinear`, together with the sharp pole bound at `s = 1`
   (`exists_re_neg_logDeriv_le_pole`).

## Files and declarations

Base/contour files in this directory are byte-identical copies of the canonical modules in
`results/lean/weil_positivity/contour/` (top level plus `m1`, `m2`, `m8`,
`smxva4tu4/m2`, `smxva4tu4/m4`), so that the types `WeilCritLineRe.ContourShiftMult`,
`WeilEF.ExplicitFormula31`, etc. are the canonical ones.  New files:

### `ThreeFourOne.lean` (namespace `WeilZeroFree`)
* `noncomputable def fΛ : ℕ → ℂ := fun n => (ArithmeticFunction.vonMangoldt n : ℂ)`.
* `neg_logDeriv_eq_tsum_fΛ {s} (hs : 1 < s.re) : -logDeriv riemannZeta s = ∑' n, LSeries.term fΛ s n`
  (wrapper around `WeilMP.neg_logDeriv_eq_tsum`).
* `re_term_fΛ (n σ t) : (LSeries.term fΛ (σ + t*I) n).re = Λ n * n^{-σ} * cos (t log n)`.
* `three_add_four_cos_add_cos_two (x) : 3 + 4 cos x + cos (2x) = 2 (1 + cos x)^2`.
* `summable_term_fΛ`.
* **`three_four_one {σ t : ℝ} (hσ : 1 < σ) : 0 ≤ (3 * (-logDeriv riemannZeta σ) + 4 * (-logDeriv riemannZeta (σ + t*I)) + (-logDeriv riemannZeta (σ + 2t*I))).re`**.
* `norm_logDeriv_le_sum {σ t} (hσ : 1 < σ) : ‖logDeriv ζ (σ+it)‖ ≤ ∑' n, Λ n * n^{-σ}`.
* `re_neg_logDeriv_eq_sum {σ} (hσ : 1 < σ) : (-logDeriv ζ σ).re = ∑' n, Λ n * n^{-σ}`.
* **`re_logDeriv_le_neg_logDeriv_re {σ t} (hσ : 1 < σ) : (logDeriv ζ (σ+it)).re ≤ (-logDeriv ζ σ).re`**
  (half-plane consequence of 3-4-1).

### `RightStrip.lean` (namespace `WeilZeroFree`)
* `chebC := Real.log 4 + 4`, `w σ n := Λ n * n^{-σ}`.
* `sum_Ioc_block_le`, `sum_Icc_split`, `sum_Icc_pow_two_le`, `geom_sum_range_le`,
  `log_le_two_mul_sqrt`.
* **`tsum_w_le {σ} (hσ1 : 1 < σ) (hσ2 : σ ≤ 2) : ∑' n, w σ n ≤ 8 * chebC / (σ - 1)`**
  (dyadic blocks + Chebyshev's `ψ(x) ≤ (log 4+4)x`).
* **`norm_logDeriv_le_right {σ T} (hT : 2 ≤ T) (hσ : 1 + 1/(2 log T) ≤ σ) :
  ‖logDeriv ζ (σ+iT)‖ ≤ 32 * chebC * T^{1/2}`** (unconditional, no zero-free region needed).

### `IntegratedReduction.lean` (namespaces `WeilZeroFree`, `WeilCritLineRe`)
* **`WeilZeroFree.LeftHorizontalEdgeVanishing : Prop`** — the corrected integrated formulation:
  ```lean
  ∀ g : ℝ → ℝ, EvenRealTest g → ∀ c : ℝ, 1 < c →
    Tendsto (fun T : ℝ => ∫ x in (1/2)..(1 + 1/(2 * Real.log T)),
      (-logDeriv riemannZeta ((x : ℂ) + (T : ℂ) * I)) *
        Phi g ((x : ℂ) + (T : ℂ) * I)) atTop (𝓝 0)
  ```
  (also `LeftHorizontalEdgeVanishingMinus` for `-T`).
* `contourErrMult_re_eq_neg_hcorr'` — the fixed-height real identity of `m2/CondAssembly`
  with the unused growth hypothesis removed.
* `exists_hcorrHalf_bound_integrated` — bounds `hcorrHalf` by the left integrated term plus
  the unconditional right-substrip contribution `C T^{1/2}/(1+T^2)`.
* **`contourShiftMult_of_leftHorizontalEdgeVanishing (hL : LeftHorizontalEdgeVanishing) : ContourShiftMult`**.
* Corollaries:
  * `explicitFormula31Mult_of_leftHorizontalEdgeVanishing`
  * `contourShiftReal_of_leftHorizontalEdgeVanishing_and_simple`
  * `explicitFormula31_of_leftHorizontalEdgeVanishing_and_simple`
* Pointwise variant: `LeftStripGrowthBound` (polynomial bound on `1/2 ≤ σ ≤ 1 + 1/(2 log T)`
  at non-exceptional `T ≥ 2`), `horizontalGrowthBoundStrip_of_leftStripGrowthBound`,
  `contourShiftMult_of_leftStripGrowthBound`,
  `explicitFormula31Mult_of_leftStripGrowthBound`,
  `contourShiftReal_of_leftStripGrowthBound_and_simple`.

### `ZeroFreeConditional.lean` (namespace `WeilZeroFree`)
* `exists_re_neg_logDeriv_le_pole : ∃ C0 ≥ 0, ∀ σ ∈ (1,2],
  (-logDeriv ζ σ).re ≤ 1/(σ-1) + C0`
  (from `ZetaLocal.neg_logDeriv_zeta_eventuallyEq_one` near 1 and Chebyshev far from 1).
* `one_le_analyticOrderNatAt_of_zeta_eq_zero`.
* `HalfPlaneLogDerivLinear : Prop` — `∃ C > 0, ∀ σ ≥ 1, ∀ t, 2 ≤ |t| →
  ‖logDeriv ζ (σ + it)‖ ≤ C log(2+|t|)`.
* `LocalRegularLinear : Prop` — the regular part at a nontrivial zero
  `ρ = β + iT`: `∃ C > 0, ∀ ρ, NontrivialZero ρ → 2 ≤ |ρ.im| → ∀ σ ≥ 1,
  Re(-ζ'/ζ(σ + i ρ.im) + m_ρ/(σ + i ρ.im - ρ)) ≤ C log(2+|ρ.im|)` where
  `m_ρ = analyticOrderNatAt ζ ρ`.
* **`zero_free_region_of_linear_halfPlane_and_local (hHalf) (hLoc) :
  ∃ c > 0, ∃ T0 ≥ 2, ∀ T ≥ T0, ∀ β, 1 - c/log T ≤ β → β < 1 →
    riemannZeta (β + iT) ≠ 0`**.

## Remaining hypotheses (exact statements)

The following are *not* proved here; they are the named missing analytic inputs.

1. `WeilZeroFree.LeftHorizontalEdgeVanishing` (integrated corrected formulation, stated
   above).  Together with `RightStrip.lean` it is exactly what remains for
   `ContourShiftMult` in this direction.  It is an integrated limit (not a pointwise bound),
   so the pole obstruction at zero ordinates does not refute it.
2. `WeilZeroFree.HalfPlaneLogDerivLinear` and `WeilZeroFree.LocalRegularLinear`
   (exact statements above): the two standard linear-polylogarithmic inputs to the
   classical zero-free region.  They are the linear-log versions of the classical bounds
   `|ζ'/ζ(σ+it)| ≪ log t` on `σ ≥ 1` and the regular part at a zero; proving them requires
   either the approximate functional equation/Phragmén–Lindelöf or the Hadamard product.
3. The pointwise restricted-strip hypothesis
   ```lean
   WeilCritLineRe.LeftStripGrowthBound :=
     ∀ c > 1, ∃ C ≥ 0, ∃ A < 1, ∀ T ≥ 2, ¬ WeilHeight.ExceptionalHeight T →
       ∀ σ ∈ [1/2, 1 + 1/(2 log T)],
         ‖logDeriv riemannZeta ((σ:ℂ) + (T:ℂ) * I)‖ ≤ C * T^A
   ```
   is shown to imply `ContourShiftMult`, but (like the literal `HorizontalGrowthBoundStrip`)
   it is expected to be **false** near a non-exceptional height `T` close to a zero
   ordinate.  The true replacement is the integrated `LeftHorizontalEdgeVanishing`.

## Axioms (`#print axioms`)

Run `lean AxiomsCheck.lean`; output: every checked declaration depends only on
`[propext, Classical.choice, Quot.sound]`:
`three_four_one`, `re_logDeriv_le_neg_logDeriv_re`, `norm_logDeriv_le_sum`, `tsum_w_le`,
`norm_logDeriv_le_right`, `exists_re_neg_logDeriv_le_pole`,
`zero_free_region_of_linear_halfPlane_and_local`,
`contourShiftMult_of_leftHorizontalEdgeVanishing`,
`explicitFormula31Mult_of_leftHorizontalEdgeVanishing`,
`contourShiftReal_of_leftHorizontalEdgeVanishing_and_simple`,
`explicitFormula31_of_leftHorizontalEdgeVanishing_and_simple`,
`contourShiftMult_of_leftStripGrowthBound`,
`explicitFormula31Mult_of_leftStripGrowthBound`.

## Rebuild

```bash
cd <repo>/.ultramath/smxvckdmw/m6
./build.sh
```
or check individual new files with
```bash
export LEAN_PATH="$PWD:$LEAN_PATH"
lean ThreeFourOne.lean
lean RightStrip.lean
lean IntegratedReduction.lean
lean ZeroFreeConditional.lean
lean AxiomsCheck.lean
```
