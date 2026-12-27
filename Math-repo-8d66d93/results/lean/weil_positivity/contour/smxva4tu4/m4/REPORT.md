# Member m4 (direction d5): Fourier/Dirichlet-series side

## Outcome (honest summary)

I did **not** prove `WeilCritLineRe.ContourShiftReal` or `WeilCritLineRe.ContourShiftMult`
unconditionally, and I do not claim to have closed Weil's explicit formula.  What is proved
(compiled, no `sorry`/`admit`/`native_decide`/`axiom`, axioms all in
`[propext, Classical.choice, Quot.sound]`) is:

1. `ContourShiftMult ↔ ExplicitFormula31Mult` and
   `ContourShiftReal ↔ WeilEF.ExplicitFormula31` (unconditional equivalences), i.e. the
   corrected contour shifts are *exactly* the corresponding explicit formulas.
2. The contour error `E(T)` **always converges** as `T → ∞` (unconditionally); the contour
   shift is precisely the assertion that the limit is `0` (equivalently, that the zero sum
   takes its explicit-formula value).
3. The multiplicity-weighted zero series is **absolutely summable** over `ℂ`, and
   `ContourShiftMult` is equivalent to the tsum identity
   `∑' ρ, [NontrivialZero ρ] · m_ρ · Φ_g(ρ) = 2 Φ_g(1) − ((primeSumGen g − archIntegral g):ℂ)`
   (and likewise `ContourShiftReal` with distinct zeros).
4. **Arbitrary-order vertical decay** of `Φ_g`: for every `n`, `‖Φ_g(s)‖ ≤ C/(1+|Im s|)^n`
   uniformly on any vertical strip `a ≤ Re s ≤ b` (better than the `1/(1+Im²)` previously
   available).
5. Consequently, the **horizontal edges vanish** under *any* pointwise polynomial growth
   bound `‖logDeriv ζ (σ ± iT)‖ ≤ C T^A` with **any real `A`** (the previous draft required
   `A < 1`), or along any sequence of heights `Y` with `|Y| → ∞`.  The `+T` and `−T` edges
   are complex conjugates, so one suffices.
6. The exact residual analytic statement for the rectangle route is isolated as a named
   proposition `WeilFourier.HorizontalEdgeVanishing` (or `HorizontalEdgeVanishingPlus`), see
   below; it is implied by polynomial growth of `ζ'/ζ` in the strip.  Mathlib and the repo
   contain no growth bound for `ζ'/ζ` on horizontal lines in the critical strip
   `1/2 ≤ Re s ≤ c` (and a uniform pointwise bound for all `T` is in fact not available: it
   would fail near zeros), so horizontal-edge control remains the missing analytic input.
7. The Fourier/Mellin–Perron limit at `c > 1` is written explicitly as an absolutely
   convergent Dirichlet series:
   `lineIntegralTrunc g c T → ∑' n, Λ(n)/√n · g(log n)`.

Because `ContourShiftReal ↔ ExplicitFormula31` and `ExplicitFormula31` is the *distinct-zero*
explicit formula (which is false if a multiple zero exists, cf. m3's
`simple_zeros_of_explicitFormula31_of_mult_of_RH`), the unconditional multiplicity-corrected
target is `ContourShiftMult` (equivalently `ExplicitFormula31Mult`), not `ContourShiftReal`.

## Files in this directory

New files (all in `.ultramath/smxva4tu4/m4/`):

* `Equivalence.lean` — equivalences with the explicit formulas.
* `FourierDecay.lean` — arbitrary-order decay of `Φ`; horizontal-edge vanishing from
  polynomial growth.
* `HorizontalEdge.lean` — named horizontal-edge hypotheses, conjugation symmetry of the two
  edges, and corollaries from polynomial growth.
* `AutomaticLimit.lean` — unconditional convergence of the contour errors; Dirichlet-series
  form of Mellin–Perron.
* `ZeroSumSeries.lean` — multiplicity bound, absolute summability of the zero series, tsum
  reformulation of the contour shifts.
* `Axioms.lean` / `Axioms.out` — `#print axioms` for every theorem proved.
* `CheckMine.lean`, `CheckEquiv.lean` — `#print axioms` / `#check` scratch checks.
* `rebuild.sh` — clean rebuild script (all copied dependency files + new files).

Copied unchanged from `results/lean/weil_positivity/contour/` (top level) so that
`WeilCritLineRe.ContourShiftReal`, `WeilContour.*`, `WeilEF.*` are the canonical types:
`WeilEFBase.lean`, `Contour.lean`, `GaussDigammaProof.lean`, `WeilZeroConv.lean`,
`ZeroCounting.lean`, `BallStripAgreement.lean`, `MellinPerron.lean`, `MultBasic.lean`,
`BallStripMult.lean`, `CritLineRe.lean`, `CritLineDefectA.lean`, `CritLineDefect.lean`,
`CorrectedReduction.lean`, `Combined.lean`, `ZeroStructure.lean`, `XiBasic.lean`,
`GrowthTest.lean`, `TopInt.lean`, `LambdaBound.lean`, `XiGrowth.lean`, `TargetA.lean`,
`TargetAMultiplicity.lean`, `FinalAssembly.lean`.
Also copied unchanged: `m4/MultOneSub.lean` → `MultOneSub.lean`,
`m4/CorrectedReductionMult.lean` → `CorrectedReductionMult.lean`,
`m6/ZeroSumConvergence.lean` → `ZeroSumConvergence.lean`,
`m5/Xi.lean` → `Xi.lean`, `m5/Summability.lean` → `Summability.lean`.

## Theorems proved (exact statements)

### `Equivalence.lean` (namespace `WeilCritLineRe`)

* `contourShiftMult_of_explicitFormula31Mult (hEF : ExplicitFormula31Mult) : ContourShiftMult`
* `contourShiftReal_of_explicitFormula31 (hEF : ExplicitFormula31) : ContourShiftReal`
* `contourShiftMult_iff_explicitFormula31Mult : ContourShiftMult ↔ ExplicitFormula31Mult`
* `contourShiftReal_iff_explicitFormula31 : ContourShiftReal ↔ WeilEF.ExplicitFormula31`
* `tendsto_zeroSum_of_contourShiftMult (hCM : ContourShiftMult) (hg : EvenRealTest g) :
    Tendsto (fun T => ∑ ρ ∈ zeroSet T, zeroMult ρ * Phi g ρ) atTop
      (𝓝 (2 * Phi g 1 - ((primeSumGen g - archIntegral g : ℝ) : ℂ)))`
* `tendsto_zeroSum_of_contourShiftReal (hCS : ContourShiftReal) (hg : EvenRealTest g) :
    Tendsto (fun T => ∑ ρ ∈ zeroSet T, Phi g ρ) atTop
      (𝓝 (2 * Phi g 1 - ((primeSumGen g - archIntegral g : ℝ) : ℂ)))`

(The same equivalences were independently obtained in m2/m3 findings; this is an independent
compilation.)

### `FourierDecay.lean` (namespace `WeilFourier`)

* `exists_norm_laplace_le_on_strip` — crude uniform bound on a vertical strip for the Laplace
  transform of a compactly supported continuous `φ`.
* `laplace_deriv_ibp` — integration by parts:
  `(s − 1/2) ∫ φ(u) e^{(s−1/2)u} du = − ∫ φ'(u) e^{(s−1/2)u} du` (compact support).
* `laplace_iteratedDeriv_eq` — iterated version:
  `(s − 1/2)^n * Φ_g(s) = (−1)^n ∫ (iteratedDeriv n (g : ℂ)) e^{(s−1/2)u} du`.
* `exists_Phi_decay_strip_pow (hg : EvenRealTest g) (a b : ℝ) :
    ∀ n : ℕ, ∃ C ≥ 0, ∀ s, a ≤ s.re → s.re ≤ b →
      ‖Phi g s‖ ≤ C / (1 + |s.im|) ^ n`
* `tendsto_horizontal_of_poly_bound_gen` — for `Y : ℝ → ℝ` with `|Y T| → ∞`, any `C ≥ 0`
  and any `A : ℝ`, if `‖logDeriv ζ (σ + i Y T)‖ ≤ C |Y T|^A` for `σ ∈ [a,b]`, then the
  horizontal-edge integral at heights `Y T` tends to `0`.
* `tendsto_horizontal_plus_of_poly_bound` / `tendsto_horizontal_minus_of_poly_bound` — the
  `+T` and `−T` specialisations at heights `±T`.

### `HorizontalEdge.lean` (namespace `WeilFourier`)

* `logDeriv_riemannZeta_conj'` — conjugation symmetry of `ζ'/ζ` (valid at zeros too).
* `horizontal_minus_eq_conj_plus` — the `−T` horizontal edge is the conjugate of the `+T`
  edge.
* `HorizontalEdgeVanishingPlus : Prop` — the `+T` horizontal-edge limit at `Re s = 1/2`.
* `HorizontalEdgeVanishing : Prop` — both horizontal-edge limits.
* `horizontalEdgeVanishing_iff_plus` — the two definitions are equivalent.
* `horizontalEdgeVanishing_of_poly_bound` / `horizontalEdgeVanishing_of_poly_bound_minus`
  — any uniform polynomial bound on `ζ'/ζ` in `1/2 ≤ Re s ≤ c` gives
  `HorizontalEdgeVanishing`.
* `norm_logDeriv_riemannZeta_conj_arg` — norm symmetry at `σ ± iT`.

### `AutomaticLimit.lean` (namespace `WeilCritLineRe`)

* `tendsto_critLineRePartial_complex` — `critLineRePartial g T → archIntegral g / 2` (complexified).
* `primeSumGen_eq_two_mul_tsum` — `primeSumGen g = 2 ∑' n, Λ(n)/√n · g(log n)` for even `g`.
* `tendsto_lineIntegralTrunc_eq_tsum` — for `c > 1`,
  `lineIntegralTrunc g c T → (∑' n, Λ(n)/√n · g(log n) : ℂ)`.
* `exists_tendsto_contourErrorMult` — the multiplicity-corrected contour error
  `E(T) = lineIntegralTrunc g c T - (Phi g 1 - ∑_{stripSet T} zeroMult*zeroWeight*Phi) - critLineRePartial g T`
  always has a limit as `T → ∞` (for every `g`, `c > 1`).
* `exists_tendsto_contourErrorReal` — same for the literal (distinct-zero) error.
* `tendsto_contourErrorMult_zero_iff_zeroSum` — pointwise equivalence between `E_mult(T) → 0`
  and convergence of `∑_{zeroSet T} zeroMult ρ * Phi g ρ` to
  `2 Φ_g(1) − ((primeSumGen g − archIntegral g):ℂ)`.
* `tendsto_contourErrorReal_zero_iff_zeroSum` — same for the literal error and distinct-zero sum.

### `ZeroSumSeries.lean` (namespace `WeilCritLineRe`)

* `analyticOrderNatAt_le_bound` — `m_ρ ≤ 4 C₀ (1+|ρ|)^2` from a multiplicity-weighted
  zero counting bound (`single_le_sum` at `T = max 2 |ρ|`).
* `analyticOrderNatAt_riemannZeta_le_of_nontrivialZero` — unconditional pointwise
  multiplicity bound `∃ C > 0, m_ρ ≤ C (1+|ρ|)^2`.
* `summable_zeroMult_Phi` —
  `Summable (fun ρ : ℂ => if NontrivialZero ρ then zeroMult ρ * Phi g ρ else 0)`
  (absolute summability of the multiplicity-weighted zero series).
* `tendsto_sum_zeroSet_zeroMult_Phi` — the `zeroSet T` truncations converge to the full
  `tsum`.
* `tendsto_sum_zeroSet_Phi` — same for the distinct-zero series (from m5's
  `summable_zero_Phi`).
* `contourShiftMult_iff_tsum_value` —
  `ContourShiftMult ↔ ∀ g, EvenRealTest g →
    (∑' ρ : ℂ, if NontrivialZero ρ then zeroMult ρ * Phi g ρ else 0)
      = 2 * Phi g 1 - ((primeSumGen g - archIntegral g : ℝ) : ℂ)`.
* `contourShiftReal_iff_tsum_value` — same with distinct-zero `tsum`.

## Exact remaining hypotheses

No unconditional proof of `ExplicitFormula31Mult`/`ContourShiftMult` (equivalently
`ExplicitFormula31`/`ContourShiftReal`) is contained here; the remaining content is exactly
the value of the absolutely convergent zero series above.  For the rectangle route, the
smallest isolated analytic statement used by this member's Fourier side is

```lean
/-- Vanishing of the `+T` horizontal edge at the standard line `Re s = 1/2`. -/
def HorizontalEdgeVanishingPlus : Prop :=
  ∀ g : ℝ → ℝ, EvenRealTest g → ∀ c : ℝ, 1 < c →
    Tendsto (fun T : ℝ => ∫ x in (1 / 2)..c,
      (-logDeriv riemannZeta ((x : ℂ) + (T : ℂ) * I)) *
        Phi g ((x : ℂ) + (T : ℂ) * I)) atTop (𝓝 0)
```

(`HorizontalEdgeVanishing` additionally includes the `−T` edge; the two are equivalent by
`horizontalEdgeVanishing_iff_plus`.)  It is implied by any uniform polynomial bound
`‖logDeriv ζ (σ + iT)‖ ≤ C T^A` on `1/2 ≤ σ ≤ c` (`horizontalEdgeVanishing_of_poly_bound`),
and even by along-sequence bounds (`tendsto_horizontal_of_poly_bound_gen`).  Mathlib and the
repo contain **no** bound of this kind for `ζ'/ζ` in the critical strip; note that a uniform
pointwise bound for *all* `T` would in fact be false near zeros of `ζ`, so the honest
integrated/along-sequence form (or a bound on `ζ'/ζ` away from zeros, Titchmarsh 9.6.1) is
what is missing analytically.

## Axioms output

All declarations listed in `Axioms.lean` print exactly:

```
depends on axioms: [propext, Classical.choice, Quot.sound]
```

(`Axioms.out` contains the full transcript; no `sorryAx`, no additional axioms.)  The copied
dependency files are the previously verified contour files (same clean axiom output).

## Rebuild

From this directory (`.ultramath/smxva4tu4/m4/`):

```bash
chmod +x rebuild.sh
./rebuild.sh
```

or explicitly:

```bash
export LEAN_PATH="$PWD:$LEAN_PATH"
for f in WeilEFBase Contour GaussDigammaProof WeilZeroConv ZeroCounting \
  BallStripAgreement MellinPerron MultBasic BallStripMult CritLineRe \
  CritLineDefectA CritLineDefect CorrectedReduction Combined MultOneSub \
  CorrectedReductionMult ZeroStructure XiBasic GrowthTest TopInt LambdaBound \
  XiGrowth TargetA TargetAMultiplicity ZeroSumConvergence FinalAssembly Xi \
  Summability Equivalence FourierDecay HorizontalEdge AutomaticLimit \
  ZeroSumSeries Axioms; do
  lean -o "$f.olean" "$f.lean"
done
```
