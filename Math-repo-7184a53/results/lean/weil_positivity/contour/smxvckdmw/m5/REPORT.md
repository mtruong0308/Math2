# m5 report — good-height bound and unconditional `ContourShiftMult`

## Outcome

The target is **closed unconditionally**, not merely reduced to a corrected hypothesis:

* `GoodHeight.contourShiftMult_of_good_heights : WeilCritLineRe.ContourShiftMult`
  (`Reduction.lean`, line 108)
* `GoodHeight.explicitFormula31Mult_unconditional : WeilCritLineRe.ExplicitFormula31Mult`
  (`Reduction.lean`, line 181)
* `GoodHeight.explicitFormulaMult_unconditional : WeilCritLineRe.ExplicitFormulaMult`
  (`Reduction.lean`, line 185)
* `GoodHeight.explicitFormula31_of_simple_unconditional :
  WeilCritLineRe.SimpleNontrivialZeros → WeilEF.ExplicitFormula31`
  (`Reduction.lean`, line 190)

No analytic growth hypothesis remains.  The distinct-zero `ExplicitFormula31` is reduced only to
the same simplicity hypothesis `SimpleNontrivialZeros` used in the repository's existing
`explicitFormula31_of_zeroCounting_contourMult_simple`.

## Why the literal `HorizontalGrowthBoundStrip` is bypassed

The literal pointwise bound at every non-exceptional height is not used and is expected to be
false near zero ordinates.  The TRUE ingredient proved here is:

* `GoodHeight.logDeriv_bound_of_good` (`GoodHeightBound.lean`, line 556): for every fixed
  `γ > 0` (with `γ ≤ 1/16`) and every `c > 1`, there are `C > 0`, `A ≥ 0` such that for all
  `T ≥ 16`, if
  `GoodHeight (γ / Real.log (T + 2)) T`, i.e. every nontrivial zero `ρ` satisfies
  `γ / Real.log (T + 2) ≤ |T - |ρ.im||`, then for every `σ ∈ [1/2, c]`,
  `‖logDeriv riemannZeta (σ + iT)‖ ≤ C * T^A`.
* `GoodHeight.exists_good_height_seq` (`GoodHeightSeq.lean`, line 146): unconditionally there
  exist `γ > 0`, `γ ≤ 1/16`, and a sequence `T : ℕ → ℝ` with `T n → ∞`, `T n ≥ 16`, and
  `GoodHeight (γ / Real.log (T n + 2)) (T n)` for every `n`.
* The bound is only needed along this sequence because the contour error
  `lineIntegralTrunc g c T - (Phi g 1 - ∑ ρ ∈ stripSet T, zeroMult ρ * zeroWeight ρ * Phi g ρ) - critLineRePartial g T`
  has an unconditional limit as `T → ∞` (`WeilCritLineRe.exists_tendsto_contourErrorMult`,
  from `AutomaticLimit.lean`).  The fixed-height rectangle identity
  `WeilCSM.contour_identity_half` and conjugation symmetry
  `WeilFourier.horizontal_minus_eq_conj_plus` then show that the error at `T n` is
  `-(1/(2πi)) · (conj I(T n) - I(T n)) → 0` using only arbitrary-order decay of `Φ`
  (`WeilFourier.exists_Phi_decay_strip_pow`).  Hence the limit is `0`, which is
  `ContourShiftMult`.

## Proof chain (files in this directory)

1. `ZetaBehav.lean`
   * `Gamma_lower_bound_strip`: for `1 ≤ Re z ≤ B` and `|Im z| ≥ 1/2`,
     `c * exp(-π |Im z|) ≤ ‖Γ z‖` (reflection formula + recurrence; no Stirling).
   * `zeta_upper_exp`: on `0 ≤ Re s ≤ B`, `1 ≤ |Im s|`,
     `‖ζ s‖ ≤ exp(C (‖s‖+3) log(‖s‖+3))` (from the completed-zeta bound
     `XiBasic.exists_completedRiemannZeta₀_bound` and the Γ lower bound).
   * `zeta_at_two_lower_aux`: `2 - π²/6 ≤ ‖ζ (2 + iT)‖` for every real `T`
     (Dirichlet series at `Re = 2` and `ζ(2) = π²/6`).
2. `BCStep.lean`
   * `exists_local_log`: holomorphic logarithm on a ball avoiding `1` and zeros of `ζ`.
   * `bc_step`: one Borel–Carathéodory propagation step.  If `|ζ| ≤ exp M` on the ball
     `B(z₀, R)` of radius `R`, `ζ` is zero-free there, and `|ζ(z₀)| ≥ exp(-N)`, then
     `exp(-(3N+2M+2)) ≤ |ζ(z)|` for `|z-z₀| ≤ R/2` and
     `‖logDeriv ζ z₀‖ ≤ 4(M+N+1)/R`.
3. `GoodHeightBound.lean`
   * `GoodHeight η T := ∀ ρ, NontrivialZero ρ → η ≤ abs (T - abs ρ.im)`.
   * `chain_lower`: iterates `bc_step` along the grid `2 - j·(η/2) + iT` with recurrence
     `Nsol N₀ M (j+1) = 3 Nsol N₀ M j + 2M + 2`.
   * `logDeriv_bound_strip` (σ ≤ 2) and `logDeriv_bound_of_good` (all `σ ≤ c`, using
     `exists_logDeriv_bound_ge_two` on `Re ≥ 2`).
4. `GoodHeightSeq.lean`
   * `exists_good_height_between`: from `WeilCritLineRe.zeroCountingBound_unconditional`
     (`ZeroCountingBound`), a measure/pigeonhole argument on the ordinate set of
     `zeroSet (4X)` produces `T' ∈ (X, 2X)` with
     `GoodHeight (γ / log(T'+2)) T'` for a small fixed `γ` (`16 γ Cz ≤ 1/2`).
   * `exists_good_height_seq`: apply at `X = 2^(n+4)`.
5. `Reduction.lean`
   * `tendsto_horizontal_plus_seq`: the upper horizontal integral tends to `0` along the
     good-height sequence from the pointwise bound and `Φ` decay.
   * `contourShiftMult_of_good_heights`, `explicitFormula31Mult_unconditional`,
     `explicitFormulaMult_unconditional`, `explicitFormula31_of_simple_unconditional`.
6. `Axioms.lean`: prints the axiom dependencies.

The repository files imported (copied verbatim from
`results/lean/weil_positivity/contour/` and its `smxva4tu4/{m4,m8}` subdirectories) provide
the canonical definitions `WeilEF`, `WeilContour`, `WeilCritLineRe`, the rectangle identity,
the unconditional zero-counting bound and the unconditional existence of the contour-error
limit.  No repository file was modified.

## Axioms

`LEAN_PATH="$PWD:$LEAN_PATH" lean Axioms.lean` outputs, for all eight checked theorems:

```
'GoodHeight.logDeriv_bound_strip' depends on axioms: [propext, Classical.choice, Quot.sound]
'GoodHeight.logDeriv_bound_of_good' depends on axioms: [propext, Classical.choice, Quot.sound]
'GoodHeight.exists_good_height_seq' depends on axioms: [propext, Classical.choice, Quot.sound]
'GoodHeight.tendsto_horizontal_plus_seq' depends on axioms: [propext, Classical.choice, Quot.sound]
'GoodHeight.contourShiftMult_of_good_heights' depends on axioms: [propext, Classical.choice, Quot.sound]
'GoodHeight.explicitFormula31Mult_unconditional' depends on axioms: [propext, Classical.choice, Quot.sound]
'GoodHeight.explicitFormulaMult_unconditional' depends on axioms: [propext, Classical.choice, Quot.sound]
'GoodHeight.explicitFormula31_of_simple_unconditional' depends on axioms: [propext, Classical.choice, Quot.sound]
```

No `sorry`, `admit`, `native_decide` or new `axiom` occurs in the new files.

## Rebuild

From this directory:

```
cd .ultramath/smxvckdmw/m5
rm -f *.olean && python3 build.py
LEAN_PATH="$PWD:$LEAN_PATH" lean Axioms.lean
```

A full clean rebuild of all 42 Lean files (36 copied repository modules + 6 new files) was
run and exited 0; the final check `LEAN_PATH="$PWD:$LEAN_PATH" lean Axioms.lean` also exits 0.
