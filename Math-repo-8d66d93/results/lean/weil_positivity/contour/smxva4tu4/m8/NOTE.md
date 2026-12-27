# m8 (direction d1) — leftover draft (not accepted)

The member's run ended without a submission ("its run ended without a solution"), so this
is a **leftover draft**, not an accepted result.  It is folded here because it compiles
cleanly: a clean-copy rebuild of all 34 `.lean` files (the order in `build.sh`, ending in
`Axioms.lean`) exits 0, there is no `sorry`/`admit`/`native_decide`/`axiom`, and the 14
`#print axioms` lines in `Axioms.out` are all
`[propext, Classical.choice, Quot.sound]`.

`REPORT.md` is the member's own report.  Main declarations (namespace `WeilCSM`):

* `HorizontalGrowthBound a b := ∃ C ≥ 0, ∃ A < 2, ∀ T ≥ 2, ∀ σ ∈ [a,b],
  ‖logDeriv riemannZeta (σ ± iT)‖ ≤ C T^A`;
  `HorizontalGrowthHalf := ∀ c > 1, HorizontalGrowthBound (1/2) c`;
* `contourShiftMult_of_horizontalGrowthBound : HorizontalGrowthHalf → ContourShiftMult`;
* `explicitFormula31Mult_of_horizontalGrowthBound : HorizontalGrowthHalf → ExplicitFormula31Mult`;
* `contourShiftReal_of_horizontalGrowthBound_simple : HorizontalGrowthHalf →
  SimpleNontrivialZeros → ContourShiftReal`;
* `explicitFormula31_of_horizontalGrowthBound_simple`, `explicitFormula_of_horizontalGrowthBound_simple`;
* rectangle/boundary ingredients: `contour_identity_half`, `tendsto_lineIntegralTrunc_half`,
  `tendsto_horizontal_half`, `zeroSum_diff_bound`, `integral_Glim_eq`, `tendsto_integral_Glit`,
  `exists_bound_Glit`.

The single missing analytic input is `HorizontalGrowthHalf` — a polynomial bound
`|ζ'/ζ(σ ± iT)| ≤ C T^A` (`A < 2`) on the strip `1/2 ≤ σ ≤ c` — not available in the
installed Mathlib.  This is the same obstruction as m2's `HorizontalGrowthBoundStrip`
(with the weaker exponent `A < 2`).  Rebuild from this directory with `./build.sh`
(`LEAN_PATH="$PWD:$LEAN_PATH" lean -o File.olean File.lean` in the order listed there).
