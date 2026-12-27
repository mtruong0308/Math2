# Member m1 (direction d7) — Vertical-line (`c`) differentiation / invariance

## Outcome

We do **not** prove `WeilCritLineRe.ContourShiftReal` or `WeilCritLineRe.ContourShiftMult`
unconditionally; both remain open (mathlib has no growth estimate for `ζ'/ζ` in the
critical strip `1/2 ≤ Re s ≤ c` and no explicit formula).  What is proved,
unconditionally and with clean axioms, is the **finite-`T` `c`-invariance of the
vertical-line truncation**:

* the exact Cauchy–Goursat identity for the `c`-difference of `lineIntegralTrunc`
  on the rectangle `[c1,c2] × [-T,T]` (`c1 > 1`);
* the quantitative bound `‖lineIntegralTrunc g c2 T − lineIntegralTrunc g c1 T‖ ≤
  B·Cg·(c2−c1)/(π(1+T²))`, hence `→ 0` as `T → ∞` **uniformly in `c` on compact
  subintervals of `(1,∞)`**;
* the exact `c`-derivative `∂_c lineIntegralTrunc g c T = (1/(2πi))·(F(c+iT) − F(c−iT))`
  (`c > 1`), and the same derivative for both contour-shift errors;
* therefore `ContourShiftMult` (resp. `ContourShiftReal`) for **all** `c > 1` is
  equivalent to its single-line form at `c = 2` (in fact at any one `c0 > 1`), and
  equivalent to convergence of the (multiplicity-)weighted zero sums to the constant
  `zeroSumLimit g = Φ_g(1) + archIntegral g/2 − primeSumGen g/2`;
* two elementary supporting estimates: a uniform bound on `‖ζ'/ζ‖` on any right
  half-plane `Re s ≥ c0 > 1` (from the von Mangoldt Dirichlet series) and a uniform
  `Φ_g` decay bound `C/(1+(Im s)²)` on any strip `a ≤ Re s ≤ b` with `a > 1/2`
  (adapted from the m2 draft).

The single analytic input still missing for the unconditional explicit formula is
`ContourShiftMult` (equivalently `ExplicitFormula31Mult`, as m3 proved independently),
which is equivalent (here, Theorem `contourShiftMult_iff_zeroSum`) to the sharp
convergence of the multiplicity-weighted zero sums.  The literal `ContourShiftReal`
additionally needs `SimpleNontrivialZeros` (open; m3's audit).

## Files

* Copied verbatim from `results/lean/weil_positivity/contour/` (read-only source):
  `WeilEFBase.lean`, `Contour.lean`, `WeilZeroConv.lean`, `ZeroCounting.lean`,
  `GaussDigammaProof.lean`, `BallStripAgreement.lean`, `MellinPerron.lean`,
  `MultBasic.lean`, `BallStripMult.lean`, `CritLineRe.lean`, `CorrectedReduction.lean`.
  These provide the definitions `WeilCritLineRe.ContourShiftReal`,
  `WeilCritLineRe.ContourShiftMult`, `WeilCritLineRe.zeroMult`,
  `WeilContour.lineIntegralTrunc`, `WeilContour.stripSet`, `WeilContour.zeroWeight`,
  `WeilCritLineRe.critLineRePartial`, `WeilEF.Phi`, `WeilEF.EvenRealTest`,
  `WeilMP.mellinPerron`, and `WeilCritLineRe.tendsto_two_mul_critLineRePartial`.
* `VerticalLine.lean` — all new results (namespace `WeilCritLineDV`), no `sorry`,
  `admit`, `native_decide` or `axiom`.
* `Axioms.lean` — `#print axioms` for all 22 new public theorems/lemmas.
* `build.sh` — builds the 11 copied `.olean` files in dependency order.

## Theorems proved (namespace `WeilCritLineDV`)

`F g s = (-logDeriv riemannZeta s) * Phi g s` and
`horizontalIntegrand g T c = (1/(2πi)) * (F g (c + iT) − F g (c − iT))`.

1. `exists_norm_logDeriv_riemannZeta_le {c0 : ℝ} (hc0 : 1 < c0) :
     ∃ B ≥ 0, ∀ s : ℂ, c0 ≤ s.re → ‖logDeriv riemannZeta s‖ ≤ B`
   (from `WeilMP.neg_logDeriv_eq_tsum` and `LSeries.norm_term_le_of_re_le_re`).
2. `exists_Phi_decay_strip {g} (hg : EvenRealTest g) {a b : ℝ} (ha : 1/2 < a) :
     ∃ C ≥ 0, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖Phi g s‖ ≤ C/(1 + s.im²)`.
3. `lineIntegralTrunc_sub_eq_integral {g} (hg) {c1 c2 T} (hc1 : 1 < c1) (hc12 : c1 ≤ c2) :
     lineIntegralTrunc g c2 T − lineIntegralTrunc g c1 T
       = (1/(2πi)) * ∫ x in c1..c2, (F g (x + iT) − F g (x − iT))`
   (Cauchy–Goursat on `[c1,c2] × [-T,T]`, `Complex.integral_boundary_rect_eq_zero_of_differentiableOn`).
4. `norm_lineIntegralTrunc_sub_le_const` (explicit constants):
   `‖lineIntegralTrunc g c2 T − lineIntegralTrunc g c1 T‖ ≤ B*Cg*(c2−c1)/Real.pi/(1+T²)`
   under the hypotheses of 1–2 on `[c1,c2]`.
5. `tendsto_lineIntegralTrunc_sub {g} (hg) (hc1 : 1 < c1) (hc2 : 1 < c2) :
     Tendsto (fun T => lineIntegralTrunc g c2 T − lineIntegralTrunc g c1 T) atTop (𝓝 0)`.
6. `tendsto_lineIntegralTrunc_congr`: if the `T → ∞` limit exists at one `c1 > 1`,
   it exists with the same value at every `c2 > 1`.
7. `hasDerivAt_lineIntegralTrunc {g} (hg) {c T} (hc : 1 < c) :
     HasDerivAt (fun c => lineIntegralTrunc g c T) (horizontalIntegrand g T c) c`.
8. `hasDerivAt_contourShiftMultError` and `hasDerivAt_contourShiftRealError`:
   both error functions `c ↦ contourShiftMultError g c T` / `c ↦ contourShiftRealError g c T`
   have derivative `horizontalIntegrand g T c` for `c > 1`.
9. `norm_horizontalIntegrand_le`: on `c ∈ [c1,c2]`, `1 < c1`,
   `‖horizontalIntegrand g T c‖ ≤ B*Cg/Real.pi/(1+T²)`.
10. `contourShiftMult_iff_at_two :
      ContourShiftMult ↔ ∀ g hg, Tendsto (fun T => contourShiftMultError g 2 T) atTop (𝓝 0)`
    and `contourShiftReal_iff_at_two` (same for `contourShiftRealError g 2 T`).
    The forward direction is trivial; the reverse direction uses only Theorem 5
    (no Mellin–Perron).
11. `contourShiftMult_at_iff` / `contourShiftReal_at_iff`: any two abscissae `c1, c2 > 1`
    give equivalent formulations.
12. `norm_contourShiftMultError_sub_le` and `norm_contourShiftRealError_sub_le`:
    for `1 < c1 ≤ c2`, `‖error g c2 T − error g c1 T‖ ≤ K/(1+T²)`.
13. `contourShiftMult_iff_zeroSum :
      ContourShiftMult ↔ ∀ g hg,
        Tendsto (fun T => ∑ ρ ∈ stripSet T, zeroMult ρ * zeroWeight ρ * Phi g ρ)
          atTop (𝓝 (zeroSumLimit g))`
    with `zeroSumLimit g = Phi g 1 + ((archIntegral g / 2 : ℝ) : ℂ) − ((primeSumGen g / 2 : ℝ) : ℂ)`,
    and `contourShiftReal_iff_zeroSum` (same with `∑ ρ ∈ stripSet T, zeroWeight ρ * Phi g ρ`).
    Uses only the unconditional `WeilMP.mellinPerron` and
    `tendsto_two_mul_critLineRePartial`.
14. Named forms `ContourShiftMultAtTwo`, `ContourShiftRealAtTwo`, `ZeroSumConverges`,
    `ZeroSumRealConverges` and `master_equivalences` collecting 10 and 13.
15. `explicitFormula31_of_at_two_mult_simple` (from `ZeroCountingBound`,
    `SimpleNontrivialZeros` and the `c = 2` multiplicity-corrected shift) and
    `explicitFormula31_of_at_two_real` (from `ZeroCountingBound` and the `c = 2`
    distinct-zero shift), by composing with the folded reductions in
    `CorrectedReduction.lean`.

## What remains — exact hypotheses

No new named hypothesis is introduced by this directory.  The remaining open inputs are
the existing ones of the repository:

* `WeilCritLineRe.ContourShiftMult` — the multiplicity-corrected contour shift
  (equivalent, by Theorem 13, to
  `∀ g, EvenRealTest g → Tendsto (fun T => ∑ ρ ∈ stripSet T, zeroMult ρ * zeroWeight ρ * Phi g ρ) atTop (𝓝 (zeroSumLimit g))`,
  and, by m3's `contourShiftMult_iff_explicitFormula31Mult`, to `ExplicitFormula31Mult`).
* `WeilCritLineRe.SimpleNontrivialZeros` — required in addition for the literal
  distinct-zero `ContourShiftReal` (and `ExplicitFormula31`); this is open (m3 proved
  that under RH, `ContourShiftMult` and `ContourShiftReal` imply it, and a multiple zero
  under RH refutes `ContourShiftReal`).

The missing analytic estimate is a growth bound for `ζ'/ζ` on the closed critical strip
`1/2 ≤ Re s ≤ c` (e.g. `‖ζ'/ζ(σ+iT)‖ ≤ C T^A` with `A < 1`, uniformly in `σ`, for
`T` away from zero ordinates; equivalently the vanishing of the horizontal-edge
integrals).  Only the easy half-plane `Re s ≥ c0 > 1` is proved here
(`exists_norm_logDeriv_riemannZeta_le`).  Mathlib has `PhragmenLindelof` and
`HadamardThreeLines` but no bounds for `ζ` or `ζ'/ζ` in the critical strip.

## Axioms

`lean Axioms.lean` prints, for all 22 declarations, lines of the form

```
'WeilCritLineDV.<name>' depends on axioms: [propext, Classical.choice, Quot.sound]
```

(22 lines, no other axioms; no `sorryAx`, `native_decide`, or user axioms).
The checked declarations are: `exists_norm_logDeriv_riemannZeta_le`,
`exists_Phi_decay_strip`, `lineIntegralTrunc_sub_eq_integral`,
`norm_lineIntegralTrunc_sub_le_const`, `tendsto_lineIntegralTrunc_sub`,
`contourShiftMult_of_at_two`, `contourShiftMult_iff_at_two`,
`contourShiftReal_iff_at_two`, `contourShiftMult_at_iff`, `contourShiftReal_at_iff`,
`tendsto_lineIntegralTrunc_congr`, `hasDerivAt_lineIntegralTrunc`,
`hasDerivAt_contourShiftMultError`, `hasDerivAt_contourShiftRealError`,
`contourShiftMult_iff_zeroSum`, `contourShiftReal_iff_zeroSum`,
`norm_contourShiftMultError_sub_le`, `norm_contourShiftRealError_sub_le`,
`norm_horizontalIntegrand_le`, `explicitFormula31_of_at_two_mult_simple`,
`explicitFormula31_of_at_two_real`, `master_equivalences`.

## Rebuild

From `.ultramath/smxva4tu4/m1/`:

```bash
./build.sh
LEAN_PATH="$PWD:$LEAN_PATH" lean -o VerticalLine.olean VerticalLine.lean
LEAN_PATH="$PWD:$LEAN_PATH" lean Axioms.lean
```

`./build.sh` builds the 11 copied base files in dependency order
(`WeilEFBase → Contour → WeilZeroConv → ZeroCounting → GaussDigammaProof →
BallStripAgreement → MellinPerron → MultBasic → BallStripMult → CritLineRe →
CorrectedReduction`).  `VerticalLine.lean` then compiles with exit 0 (roughly 25 s).
