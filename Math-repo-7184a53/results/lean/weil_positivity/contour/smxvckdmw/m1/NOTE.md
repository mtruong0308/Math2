# m1 (direction d9) — leftover draft (not accepted)

The member's run ended without a submission ("its run ended without a solution"), so this
is a **leftover draft**, not an accepted result.  It is folded here verbatim (the 48
`.lean` files and the member's six compiler-log `.txt` files) because it compiles
cleanly: a clean rebuild of all 48 `.lean` files in dependency order (`.scratch/verify_v5_m1b`)
exits 0, there is no `sorry`/`admit`/`native_decide`/`axiom`, and
`lean AxiomCheck.lean` (exit 0) prints 18 `#print axioms` lines, all
`[propext, Classical.choice, Quot.sound]`.

The draft belongs to the good-height programme later closed unconditionally by m5
(`../m5/`, `GoodHeight.contourShiftMult_of_good_heights`); kept as a labelled leftover,
it is superseded by that directory.

Files: 40 byte-identical canonical copies of `results/lean/weil_positivity/contour/`
sources, plus eight new or adapted files —
`GammaBound.lean`, `RealGammaBound.lean`, `ZetaStripGrowth.lean`, `MainTheorems.lean`,
`GoodHeightReduction.lean`, `Corollaries.lean`, `AxiomCheck.lean`, `Test.lean` (the last
a 3-line `#check`).  `GoodHeightReduction.lean` and `GammaBound.lean` are adapted from
same-named files elsewhere in `contour/`; the rest are new.

Main declarations (namespaces `GammaVertical`, `ZC`, `ZetaStripGrowth`,
`GoodHeightReduction`):

* `GammaVertical.norm_Gamma_vertical_le`, `norm_Gamma_vertical_le_abs` : for `a > 0`,
  `1 ≤ |T|`, `‖Γ(a + iT)‖ ≤ exp 1 · Γ(a) · (π|T|/2)^a · exp(-π|T|/2)` (contour shift
  `Gamma_contour_shift`); `ZC.Gamma_le_exp_mul_log` (real Γ bound);
* `ZetaStripGrowth.zeta_two_add_mul_I_bounds`, `zeta_neg_one_add_mul_I_bound`,
  `zeta_crude_growth`;
* `ZetaStripGrowth.F_bound_strip` : `F z = ζ₁ z / (z+2)^3` bounded on `-1 ≤ Re z ≤ 2`
  (Phragmén–Lindelöf from `F_bound_re_two`, `F_bound_re_neg_one`, `F_growth_O`);
  `zeta_growth_of_ge_quarter`, `zeta_deriv_growth_of_ge_quarter` (Cauchy estimate);
* `ZetaStripGrowth.zeta_strip_growth (c) (hc : 1 < c) : ∃ C > 0, ∀ σ ∈ [1/2, c],
  ∀ T : ℝ, 2 ≤ |T| → ‖ζ(σ + iT)‖ ≤ C |T|²`, and
  `zeta_deriv_strip_growth` with `‖ζ'(σ + iT)‖ ≤ C |T|²`;
* `GoodHeightReduction.GoodHeight T := ∀ ρ, NontrivialZero ρ → 1 / T^2 ≤ |ρ.im − T|`;
  `exists_goodHeight_interval : ∀ δ > 0, ∀ᶠ T in atTop, ∃ T′ ∈ [T, T + δ], GoodHeight T′`
  (from `zeroCountingBound_unconditional`);
  `GoodHeightBound` : `∀ c > 1, ∃ C ≥ 0, ∃ A, ∀ T ≥ 2, GoodHeight T → ∀ σ ∈ [1/2, c],
  ‖ζ′/ζ(σ ± iT)‖ ≤ C T^A`;
  `contourShiftMult_of_goodHeightBound : GoodHeightBound →
  WeilCritLineRe.ContourShiftMult` (via `goodHeight_hcorr_bound`,
  `contourErrMult_eq_neg_hcorr`, `tendsto_zero_of_dense_good_bound`);
* `GoodHeightLowerBound := ∀ c > 1, ∃ B ≥ 0, ∀ T ≥ 2, GoodHeight T → ∀ σ ∈ [1/2, c],
  T^(−B) ≤ ‖ζ(σ + iT)‖`; `goodHeightBound_of_lowerBound : GoodHeightLowerBound →
  GoodHeightBound` (uses `zeta_deriv_strip_growth`);
  `contourShiftMult_of_goodHeightLowerBound`;
* `Corollaries.lean`: `explicitFormula31Mult_of_goodHeightBound`,
  `explicitFormula31_of_goodHeightBound_simple`,
  `explicitFormula31Mult_of_goodHeightLowerBound`,
  `explicitFormula31_of_goodHeightLowerBound_simple`.
