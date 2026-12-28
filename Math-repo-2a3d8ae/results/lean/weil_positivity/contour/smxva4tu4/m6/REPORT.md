# m6 (direction d6) — height-variable regularity and the exceptional-height reduction

Directory: `.ultramath/smxva4tu4/m6/`.
New file: `HeightReduction.lean` (compiles, exit 0, no `sorry`/`admit`/`native_decide`/`axiom`).
`AxiomCheck.lean` prints axioms and types of all main declarations.

All other `.lean` files in the directory are verbatim copies of
`results/lean/weil_positivity/contour/` (top level; `Exp.lean`, `RectResidue.lean`,
`ZetaLocal.lean` from `contour/m2/`).  They import the canonical definitions
`WeilCritLineRe.ContourShiftReal`, `WeilCritLineRe.ContourShiftMult`, `WeilContour.*`,
`WeilEF.*`; `HeightReduction.lean` imports `CorrectedReduction` and `FinalAssembly`.

## What this direction proves (all in `namespace WeilHeight`, file `HeightReduction.lean`)

### 0. Exceptional heights

* `ExceptionalHeight (T : ℝ) : Prop := ∃ ρ, WeilEF.NontrivialZero ρ ∧ |ρ.im| = T`.
  These are exactly the heights at which the truncated zero sum
  `∑ ρ ∈ stripSet T, …` has a jump (and at which a horizontal edge of the contour
  rectangle can pass through a zero).
* `exists_good_height_near (T : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ T', |T' - T| < ε ∧ ¬ ExceptionalHeight T'`.
  (Because `zeroSet (|T| + ε + 3)` is finite, only finitely many `|Im ρ|` can lie in
  `[T-ε, T+ε]`.)

### 1. Continuity in the height variable `T`

* `continuous_neg_logDeriv_vertical {c : ℝ} (hc : 1 < c) : Continuous (fun t : ℝ => -logDeriv riemannZeta ((c : ℂ) + Complex.I * (t : ℂ)))`
  (from the Dirichlet series `WeilMP.neg_logDeriv_eq_tsum` and uniform convergence).
* `continuous_lineIntegralTrunc {g} (hg : EvenRealTest g) {c : ℝ} (hc : 1 < c) : Continuous (fun T : ℝ => lineIntegralTrunc g c T)`.
* `critR g t := (∫ u, g u * Real.cos (t * u)) * (-(1/2) log π + (1/2) Re ψ(1/4 + i t / 2))`,
  `continuous_critR : Continuous (critR g)`,
  `critLineRePartial_eq_integral : critLineRePartial g T = (1/2π) * ∫ t in (-T)..T, critR g t`,
  `continuous_critLineRePartial : Continuous (fun T => critLineRePartial g T)`.

(The a.e. identity `Re[(-ζ'/ζ)(1/2+it) Φ(1/2+it)] = critR g t` is the one from
`WeilContour.ae_re_neg_logDeriv_zeta_critical_line`.)

### 2. Quantitative increment bounds (constants independent of `T`)

* `exists_lineIntegralTrunc_lipschitz : ∃ K ≥ 0, ∀ T T', ‖lineIntegralTrunc g c T − lineIntegralTrunc g c T'‖ ≤ K * |T − T'|`
  (for `c > 1`; uses `‖−ζ'/ζ(c+it)‖ ≤ A` from the Dirichlet series and
  `‖Φ g (c+it)‖ ≤ C` from `WeilMP.norm_Phi_le_vertical`).
* `exists_critLineRePartial_lipschitz : ∃ K ≥ 0, ∀ T T', |critLineRePartial g T − critLineRePartial g T'| ≤ K * |T − T'|`.
* `norm_strip_mult_sub_le : ∃ K ≥ 0, ∀ T T' ≥ 2, |T − T'| ≤ 1 →`
  `‖∑_{stripSet T} m_ρ w_ρ Φ ρ − ∑_{stripSet T'} m_ρ w_ρ Φ ρ‖ ≤ K (T+3) log(T+3) / (1 + (T−1)^2)`
  (uses `TargetAMultiplicity`/`FinalAssembly.multZeroCountingBound_unconditional`).
* `norm_strip_sub_le :` the same bound for `∑_{stripSet T} zeroWeight ρ * Phi g ρ`
  (uses `zeroCountingBound_unconditional`).
* `tendsto_poly_log_div_quad : Tendsto (fun T => (T+3) log(T+3)/(1+(T−2)^2)) atTop (𝓝 0)`.
* `jumpMult g T := ∑_{ρ ∈ (stripSet T).filter (|ρ.im| = T)} m_ρ w_ρ Φ ρ`,
  `jumpReal g T := ∑_{ρ ∈ (stripSet T).filter (|ρ.im| = T)} w_ρ Φ ρ`;
  `tendsto_jumpMult : Tendsto (jumpMult g) atTop (𝓝 0)`,
  `tendsto_jumpReal : Tendsto (jumpReal g) atTop (𝓝 0)`:
  the jumps of the zero sums at exceptional heights tend to `0`.

### 3. The gluing lemma and the reduction

* `contourErrMult g c T` and `contourErrReal g c T` are the two error expressions
  (definitionally equal to the expressions in `WeilCritLineRe.ContourShiftMult` and
  `WeilCritLineRe.ContourShiftReal`).
* `tendsto_zero_of_generic_bound {E err} (herr : Tendsto err atTop (𝓝 0))`
  `(hgen : ∀ᶠ T in atTop, ¬ ExceptionalHeight T → ‖E T‖ ≤ err T)`
  `(happrox : ∀ δ > 0, ∀ᶠ T in atTop, ∃ T', |T' − T| < δ ∧ ¬ ExceptionalHeight T' ∧ ‖E T − E T'‖ < δ) :`
  `Tendsto E atTop (𝓝 0)`.
* `tendsto_contourErrMult_of_generic` and `tendsto_contourErrReal_of_generic`:
  the approximation hypothesis `happrox` is derived from the increment bounds above
  (`E(T) = F(T) + Z(T) − C(T)` with `C` Lipschitz, `F` Lipschitz, and `Z` controlled by
  `zeroCountingBound`/`multZeroCountingBound`).
* `GenericContourShiftMult` and `GenericContourShiftReal`: the resulting
  "generic-height" statements:
  ```
  GenericContourShiftMult := ∀ g, EvenRealTest g → ∀ c, 1 < c →
    ∃ err, Tendsto err atTop (𝓝 0) ∧
      ∀ᶠ T in atTop, ¬ ExceptionalHeight T → ‖contourErrMult g c T‖ ≤ err T
  ```
  (and the same with `contourErrReal`).
* **Equivalences**
  * `contourShiftMult_iff_generic : ContourShiftMult ↔ GenericContourShiftMult`
  * `contourShiftReal_iff_generic : ContourShiftReal ↔ GenericContourShiftReal`
  * `contourShiftMult_of_generic : GenericContourShiftMult → ContourShiftMult`
  * `contourShiftReal_of_generic : GenericContourShiftReal → ContourShiftReal`
* **Consequences for the explicit formula**
  * `explicitFormula31_of_generic_mult_simple : SimpleNontrivialZeros → GenericContourShiftMult → WeilEF.ExplicitFormula31`
  * `explicitFormula31_of_generic_real : GenericContourShiftReal → WeilEF.ExplicitFormula31`

## What remains (exact statement)

The only missing input is the analytic estimate at non-exceptional heights, i.e.
`WeilHeight.GenericContourShiftMult` (equivalently `WeilCritLineRe.ContourShiftMult`, by
`contourShiftMult_iff_generic`), or `WeilHeight.GenericContourShiftReal` (equivalently
`WeilCritLineRe.ContourShiftReal`):

```
∀ g, EvenRealTest g → ∀ c, 1 < c →
  ∃ err, Tendsto err atTop (𝓝 0) ∧
    ∀ᶠ T in atTop, ¬ ExceptionalHeight T → ‖contourErrMult g c T‖ ≤ err T
```

Nothing in this file proves that estimate; it concerns the analytic comparison of
`lineIntegralTrunc g c T` with `critLineRePartial g T` and the zero sum (horizontal-edge
vanishing in the critical strip and the `Re s = a ↓ 1/2` edge limit), which is the
residue-theorem / Hadamard content owned by the other directions.  Relation to the
literal statement: this file does **not** prove `ContourShiftMult` or `ContourShiftReal`
unconditionally; it proves that the exceptional heights `T = |Im ρ|` (where the rectangle
boundary can pass through a zero and the zero sum jumps) are *not* an obstruction:
the literal `Tendsto … atTop` statements are equivalent to their non-exceptional-height
form, and the jumps tend to `0`.

## Axioms

`LEAN_PATH="$PWD:$LEAN_PATH" lean AxiomCheck.lean` prints for every theorem below:

```
'WeilHeight.exists_good_height_near' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeilHeight.continuous_lineIntegralTrunc' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeilHeight.continuous_critLineRePartial' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeilHeight.exists_lineIntegralTrunc_lipschitz' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeilHeight.exists_critLineRePartial_lipschitz' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeilHeight.norm_strip_mult_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeilHeight.norm_strip_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeilHeight.tendsto_jumpMult' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeilHeight.tendsto_jumpReal' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeilHeight.tendsto_zero_of_generic_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeilHeight.tendsto_contourErrMult_of_generic' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeilHeight.tendsto_contourErrReal_of_generic' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeilHeight.contourShiftMult_of_generic' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeilHeight.contourShiftReal_of_generic' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeilHeight.contourShiftMult_iff_generic' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeilHeight.contourShiftReal_iff_generic' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeilHeight.explicitFormula31_of_generic_mult_simple' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeilHeight.explicitFormula31_of_generic_real' depends on axioms: [propext, Classical.choice, Quot.sound]
```

No other axioms; no `sorry`, `admit`, `native_decide`.

## Rebuild

From this directory (`.ultramath/smxva4tu4/m6/`), with the copied sources:

```bash
cd .ultramath/smxva4tu4/m6
export LEAN_PATH="$PWD:$LEAN_PATH"
for f in WeilEFBase GaussDigammaProof Contour WeilZeroConv ZeroCounting CritLineRe \
         BallStripAgreement MellinPerron MultBasic BallStripMult CorrectedReduction \
         ZeroStructure XiBasic GrowthTest TopInt LambdaBound XiGrowth TargetA \
         TargetAMultiplicity FinalAssembly; do
  lean -o "$f.olean" "$f.lean" || exit 1
done
lean -o HeightReduction.olean HeightReduction.lean
lean AxiomCheck.lean
```

(All 21 base files are byte-identical to the folded files in
`results/lean/weil_positivity/contour/` except `Exp.lean`, `RectResidue.lean`,
`ZetaLocal.lean` which are from `contour/m2/`; `HeightReduction.lean` only imports
`CorrectedReduction` and `FinalAssembly`.)
