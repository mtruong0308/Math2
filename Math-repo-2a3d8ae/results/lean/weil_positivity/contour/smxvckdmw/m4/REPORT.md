# m4 (direction d2) — Refutation of the literal pointwise bounds and an averaged reduction to `ContourShiftMult`

Directory: `.ultramath/smxvckdmw/m4/`

## Outcome in one paragraph

The literal pointwise growth statements `WeilCritLineRe.HorizontalGrowthBoundStrip`,
`WeilCSM.HorizontalGrowthBound (1/2) c` and `WeilCSM.HorizontalGrowthHalf` are **false**
as soon as `ζ` has a nontrivial zero in the closed strip `1/2 ≤ Re s ≤ c` at height
`|Im ρ| ≥ 2`: near the zero ordinate `γ = |Im ρ|`, `ζ'/ζ(β + iT) ≈ m/(i(T − γ))` blows
up, while the non-exceptional heights `T` are dense near `γ`.  This is proved in
`Refute.lean`, conditional on the named hypothesis `WeilRefute.ZeroInStrip c`
(existence of such a zero is true mathematically — the first zero is at `1/2 + 14.13… i`
— but is not available in Mathlib; only discreteness/finiteness of the zero set is
formalised).

The corrected **averaged** replacement is `WeilAveraged.LocalAverageLogDerivBound`: a
polynomial `L¹` bound in `(σ,t)` for `ζ'/ζ` over slabs `[T,T+δ] × [1/2,c]`, for some
exponent `A` (no restriction on `A`).  `Averaged.lean` proves
`LocalAverageLogDerivBound → ContourShiftMult` (and hence the multiplicity-weighted
explicit formula, and the literal contour shift under simplicity of zeros).  This is the
smallest analytic input left in this route; it is not proved here or in Mathlib/repo.

## Named hypotheses (exact statements)

### 1. Zero existence used for the refutation (`Refute.lean`)

```lean
def WeilRefute.ZeroInStrip (c : ℝ) : Prop :=
  ∃ ρ : ℂ, WeilEF.NontrivialZero ρ ∧ 1 / 2 ≤ ρ.re ∧ ρ.re ≤ c ∧ 2 ≤ |ρ.im|
```

### 2. Averaged analytic input (`Averaged.lean`)

```lean
noncomputable def WeilAveraged.slabL (c : ℝ) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal ‖logDeriv riemannZeta ((x : ℂ) + (t : ℂ) * I)‖
    ∂(volume.restrict (Set.Ioc (1 / 2 : ℝ) c))

def WeilAveraged.LocalAverageLogDerivBound : Prop :=
  ∀ c : ℝ, 1 < c → ∃ C : ℝ, 0 ≤ C ∧ ∃ A : ℝ,
    ∀ T : ℝ, 2 ≤ T → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      (∫⁻ t, slabL c t ∂(volume.restrict (Set.Ioc T (T + δ))))
        ≤ ENNReal.ofReal (C * δ * T ^ A)
```

`slabL c t` is the `ℝ≥0∞`-valued `L¹` norm in `σ ∈ [1/2,c]` of `ζ'/ζ(σ + it)`;
the hypothesis says its average over `t ∈ [T,T+δ]` is polynomially bounded by `C T^A`.
Because the inner integral is an `lintegral` (not a junk-valued Bochner integral), it is
`∞` exactly at a zero ordinate lying in the strip; taking the outer `lintegral` ignores
that countable set.  Thus the hypothesis is unaffected by the pole of `ζ'/ζ` at zeros,
unlike the literal pointwise `HorizontalGrowthBoundStrip`.

## Theorems proved

### `Refute.lean` (namespace `WeilRefute`)

* `tendsto_norm_logDeriv_at_analytic_zero` — for analytic `f : ℂ → ℂ` at `ρ` with
  finite analytic order and `f ρ = 0`,
  `Tendsto (fun z => ‖logDeriv f z‖) (𝓝[≠] ρ) atTop`.
  Proof: write `f = (· - ρ)^m * g` with `g ρ ≠ 0` (Mathlib `AnalyticAt.analyticOrderAt_ne_top`),
  so `logDeriv f z = m/(z-ρ) + logDeriv g z` on a punctured neighbourhood; the second
  term is bounded and `m ≥ 1`.
* `analyticOrderAt_riemannZeta_ne_top` — `ζ` has finite order at every nontrivial zero
  (using connectedness of `{1}ᶜ` and `ζ(2) ≠ 0`).
* `tendsto_norm_logDeriv_riemannZeta_at_nontrivialZero` — `‖ζ'/ζ‖ → +∞` at every
  nontrivial zero.
* `false_of_pointwise_bound_above_zero` — if `ZeroInStrip c`, no bound
  `‖logDeriv ζ (σ + iT)‖ ≤ C T^A` can hold for all `T ≥ 2` non-exceptional and all
  `σ ∈ [1/2,c]`.  Given a zero with `γ = |Im ρ| ≥ 2`, one picks non-exceptional
  `T n → γ` (`WeilHeight.exists_good_height_near`, with `T n > γ`), sets
  `z n = ρ.re + i T n → ρ' := ρ.re + i|Im ρ|` (a nontrivial zero), and contradicts
  `‖ζ'/ζ(z n)‖ → ∞` with the bound `≤ C T n^A`.
* `not_horizontalGrowthBoundStrip_of_zero` — `1 < c → ZeroInStrip c → ¬ HorizontalGrowthBoundStrip`.
* `not_pointwise_poly_bound_of_zero` — the same for the weak predicate
  `∃ C ≥ 0, ∃ A, ∀ T ≥ 2, ¬ExceptionalHeight T → ∀ σ ∈ [1/2,c], ‖ζ'/ζ(σ+iT)‖ ≤ C T^A`.
* `not_weilCSM_horizontalGrowthBound_of_zero` — `ZeroInStrip c → ¬ WeilCSM.HorizontalGrowthBound (1/2) c`.
* `not_weilCSM_horizontalGrowthHalf_of_zero` — `1 < c → ZeroInStrip c → ¬ WeilCSM.HorizontalGrowthHalf`.

### `Averaged.lean` (namespace `WeilAveraged`)

Structural and analytic ingredients:

* `contourErrMult_re_eq_neg_hcorr` — growth-free version of
  `WeilCritLineRe.contourErrMult_re_eq_neg_hcorr`: for non-exceptional `T > 0`,
  `(contourErrMult g c T).re = -(hcorrHalf g c T).re` (the old lemma took
  `HorizontalGrowthBoundStrip` as an unused argument; the proof uses only
  `CriticalLineBoundaryLimit`, proved in `BoundaryFromM8`).
* `contourErrMult_im_zero` — `(contourErrMult g c T).im = 0`.
* `exists_contourErrMult_approx_lipschitz` — uniform approximate Lipschitz bound:
  there are `K, KZ ≥ 0` with, for `T,T' ≥ 2`, `|T-T'| ≤ 1`,
  `‖contourErrMult g c T - contourErrMult g c T'‖ ≤ K |T-T'| + KZ (T+3) log(T+3)/(1+(T-2)^2)`.
* `continuousOn_logDeriv_horizontal` — continuity of `ζ'/ζ` on a horizontal segment
  avoiding zeros (and the pole `1`).
* `norm_horizontal_integral_le_integral_good` — for arbitrary `N` and `Y ≠ 0`, if
  `‖Φ g s‖ ≤ Cg/(1+|s.im|)^N` on the strip and `ζ` does not vanish on the segment,
  `‖∫_{a}^{b} (-ζ'/ζ) Φ‖ ≤ Cg/(1+|Y|)^N · ∫_{a}^{b} ‖ζ'/ζ‖`.
* `norm_hcorrHalf_le_integral` — at non-exceptional `T > 0`,
  `‖hcorrHalf g c T‖ ≤ Cg/(1+|T|)^N · ∫_{1/2}^{c} ‖ζ'/ζ(σ+iT)‖ dσ`
  (using conjugation symmetry for the `-T` edge).
* `countable_exceptionalHeight` — the set `{T | ExceptionalHeight T}` is countable
  (in fact locally finite; shown as a countable union of images of the finite sets
  `WeilEF.zeroSet (n+3)`).
* `zeroSum_eventually_const` — the zero sum `∑ ρ ∈ stripSet T, …` is locally constant
  at every non-exceptional height.
* `measurable_contourErrMult` — `T ↦ contourErrMult g c T` is Borel measurable
  (continuous off the countable exceptional set).
* `slabL_eq_ofReal_integral` — at non-exceptional `t > 0`, `slabL c t` is
  `ofReal` of the ordinary Bochner integral `∫_{1/2}^{c} ‖ζ'/ζ(σ+it)‖ dσ`.
* `ofReal_norm_contourErrMult_le` — for non-exceptional `t > 0`,
  `ofReal ‖contourErrMult g c t‖ ≤ ofReal (Cg/(1+|t|)^N) * slabL c t`.
* `lintegral_contourErrMult_le_slab` — integrating over `t ∈ [T,T+δ]` (`T ≥ 2`):
  `∫⁻_{T}^{T+δ} ofReal ‖contourErrMult‖ ≤ ofReal (Cg/(1+|T|)^N) * ∫⁻_{T}^{T+δ} slabL`.
* `exists_small_norm_of_lintegral_bound` — first-moment extraction: if
  `∫⁻_{T}^{T+δ} ofReal ‖f‖ ≤ ofReal (K δ T^B)` with `0 < δ ≤ 1`, then some
  `t ∈ (T, T+δ]` has `‖f t‖ ≤ K T^B`.

Main results:

* `tendsto_contourErrMult_of_localAverageLogDerivBound` —
  `LocalAverageLogDerivBound → ∀ g, EvenRealTest g → ∀ c > 1, Tendsto (fun T => contourErrMult g c T) atTop (𝓝 0)`.
  Proof: choose `N : ℕ` with `A < N` and use `WeilFourier.exists_Phi_decay_strip_pow`
  to get `‖Φ g s‖ ≤ Cg/(1+|s.im|)^N`; combine
  `lintegral_contourErrMult_le_slab` with the hypothesis to get
  `∫⁻_{T}^{T+δ} ofReal ‖contourErrMult‖ ≤ ofReal (Cg C δ T^{A-N})`; extract a point
  `t ∈ (T,T+δ]` with `‖contourErrMult g c t‖ ≤ Cg C T^{A-N}` and use
  `exists_contourErrMult_approx_lipschitz` to transfer from `t` back to `T`.
* `contourShiftMult_of_localAverageLogDerivBound` —
  `LocalAverageLogDerivBound → WeilCritLineRe.ContourShiftMult`.
* `explicitFormula31Mult_of_localAverageLogDerivBound` —
  `LocalAverageLogDerivBound → WeilCritLineRe.ExplicitFormula31Mult`
  (via `WeilCritLineRe.contourShiftMult_iff_explicitFormula31Mult`).
* `contourShiftReal_of_localAverageLogDerivBound_and_simple` —
  `LocalAverageLogDerivBound → SimpleNontrivialZeros → WeilCritLineRe.ContourShiftReal`.

## Files

Written by me:

| file | contents |
|---|---|
| `Refute.lean` | analytic-order blow-up of `ζ'/ζ`, refutations of the literal pointwise bounds |
| `Averaged.lean` | averaged `L¹` hypothesis `LocalAverageLogDerivBound` and its implication to `ContourShiftMult` |
| `Main.lean` | imports `Refute` and `Averaged` |
| `Axioms.lean`, `Axioms.txt` | `#print axioms` transcript (24 entries, all clean) |
| `build.sh` | full rebuild of copied dependencies + these files |

Copied verbatim (read-only sources, so all types are the canonical `WeilCritLineRe` /
`WeilContour` / `WeilEF` / `WeilHeight` / `WeilCSM` ones):

* from `results/lean/weil_positivity/contour/smxva4tu4/m2/`: the complete dependency
  closure used by that directory's `build.sh`
  (`WeilEFBase Contour GaussDigammaProof WeilZeroConv ZeroCounting BallStripAgreement
  MellinPerron MultBasic MultOneSub BallStripMult CritLineRe CorrectedReduction
  CritLineAux CritLineFix CorrectedReductionMult ZeroStructure XiBasic GrowthTest
  TopInt LambdaBound XiGrowth TargetA TargetAMultiplicity FinalAssembly PVBridge
  LiteralBridge RealPartReduction RectResidue ZetaLocal ContourShiftRect HeightReduction
  CondAux CondBoundary CondAssembly AuxLemmas BoundarySetup BoundaryLimit BoundaryMain
  BoundaryFinal BoundaryFromM8`);
* from `contour/smxva4tu4/m4/`: `FourierDecay.lean`, `HorizontalEdge.lean`;
* from `contour/smxva4tu4/m8/`: `MainTheorem.lean`, `Assembly.lean`, `Final.lean`.

## Axioms

`lean Axioms.lean` exits 0.  Every one of the 24 `#print axioms` entries is contained in
`[propext, Classical.choice, Quot.sound]`.  No `sorry`, `admit`, `native_decide` or
`axiom` occurs in `Refute.lean` or `Averaged.lean`:

```bash
grep -n "sorry\|admit\|native_decide\|axiom " Refute.lean Averaged.lean   # no output
```

## Rebuild

From `.ultramath/smxvckdmw/m4/`:

```bash
./build.sh          # builds all copied dependencies and then Refute, Averaged, Main
lean Axioms.lean
```

(`build.sh` runs `export LEAN_PATH="$PWD:$LEAN_PATH"` and one
`lean -o "$f.olean" "$f.lean"` per file, in dependency order.)  Equivalently, with the
copied `.olean` files already present:

```bash
export LEAN_PATH="$PWD:$LEAN_PATH"
lean Refute.lean && lean Averaged.lean && lean Axioms.lean
```

## What remains open

In this direction the remaining unproved input is exactly:

* `WeilRefute.ZeroInStrip c` (only needed to refute the false literal statements;
  existence of a nontrivial zero is not in Mathlib);
* `WeilAveraged.LocalAverageLogDerivBound` (the averaged polynomial `L¹` bound for
  `ζ'/ζ` on slabs `[T,T+δ] × [1/2,c]`, sufficient for `ContourShiftMult`).
