# Audit report — member m3 (direction d8), swarm `smxv8777k`

## Outcome in one paragraph

I did **not** prove Target A (`WeilZeroConv.ZeroCountingBound`) or the literal Target B
(`WeilEF.ExplicitFormula31`) unconditionally — and I prove below that the literal
Target B cannot be approached unconditionally without settling a famous open problem:
given the multiplicity-corrected explicit formula `ExplicitFormula31Mult`, the literal
distinct-zero formula `ExplicitFormula31` together with `RiemannHypothesis` implies that
**every nontrivial zero of ζ is simple** (`WeilAudit.simple_zeros_of_explicitFormula31_of_mult_of_RH`).
I also formalize the critical-line defect of `WeilContour.CritLineIntegrable`:
`CritLineIntegrable` forces ζ to have **no zeros on `Re s = 1/2`**
(`WeilAudit.critLineIntegrable_imp_no_critical_zero`), and at a critical-line zero the
literal `critLinePartial g T` is the junk value `0` for `T > |Im ρ|`, so the literal
`ContourShiftStrip` loses the archimedean term.

All Lean files below compile with `lean` exit 0, contain no `sorry`/`admit`/
`native_decide`/`axiom`, and every `#print axioms` line is
`[propext, Classical.choice, Quot.sound]` (32 declarations checked, file
`axioms_output.txt`).

On the positive side, I also prove (Part 5) the **unconditional multiplicity-weighted
Riemann–von Mangoldt bound** `WeilMultZC.multZeroCountingBound`, i.e.
`Σ_{ρ ∈ zeroSet T} analyticOrderNatAt riemannZeta ρ = O(T log T)`, by adapting m1's
Jensen proof of `ZeroCountingBound`.  This removes the simplicity hypothesis from
`MultZeroCountingBound` and plugs directly into m4's multiplicity-corrected assembly
(only `ContourShiftMult` remains for `ExplicitFormula31Mult`).

## Files (all in this directory)

| file | contents |
|---|---|
| `weil_explicit_formula.lean` | verbatim copy of `results/lean/weil_positivity/weil_explicit_formula.lean` (namespace `WeilEF`) |
| `Contour.lean` | copy of `leftovers/m4_contour/Contour.lean` (namespace `WeilContour`, with `import weil_explicit_formula`) |
| `FM.lean`, `GammaBound.lean`, `ZetaGrowth.lean`, `Growth.lean`, `WeilZeroConv.lean`, `ZeroCounting.lean`, `ZeroCountingProof.lean` | verbatim copies of m1's ZC development (used by `MultZeroCounting.lean`) |
| `MultZeroCounting.lean` | unconditional multiplicity-weighted Riemann–von Mangoldt bound (`WeilMultZC.multZeroCountingBound`) |
| `Audit1_TestFunction.lean` | existence of an even real test function with `Φ_g(1/2 + i t0) ≠ 0` |
| `Audit2_CritLine.lean` | multiplicity/local factorization, non-integrability at critical-line zeros, `CritLineIntegrable → no critical-line zeros` |
| `Audit3_Multiplicity.lean` | multiplicity-corrected zero side `zeroSide31Mult`, `ExplicitFormula31Mult`, defect identities |
| `Audit4_Simplicity.lean` | the RH simplicity theorem: literal + corrected formula + RH ⇒ all zeros simple |
| `Audit5_ContourDefect.lean` | literal `ContourShiftStrip` at a critical-line zero forces `zeroSide31 → primeSumGen` |
| `WeilAudit.lean` | entry point importing the five audit files and `MultZeroCounting.lean` |
| `Axioms.lean`, `axioms_output.txt` | `#print axioms` checks and their output |
| `CheckStatements.lean` | `#check` printout of all public statements |

## Rebuild

```bash
cd .ultramath/smxv8777k/m3
LEAN_PATH="$PWD:$LEAN_PATH" lean -o weil_explicit_formula.olean weil_explicit_formula.lean
LEAN_PATH="$PWD:$LEAN_PATH" lean -o FM.olean FM.lean
LEAN_PATH="$PWD:$LEAN_PATH" lean -o GammaBound.olean GammaBound.lean
LEAN_PATH="$PWD:$LEAN_PATH" lean -o ZetaGrowth.olean ZetaGrowth.lean
LEAN_PATH="$PWD:$LEAN_PATH" lean -o Growth.olean Growth.lean
LEAN_PATH="$PWD:$LEAN_PATH" lean -o Contour.olean Contour.lean
LEAN_PATH="$PWD:$LEAN_PATH" lean -o Audit1_TestFunction.olean Audit1_TestFunction.lean
LEAN_PATH="$PWD:$LEAN_PATH" lean -o Audit2_CritLine.olean Audit2_CritLine.lean
LEAN_PATH="$PWD:$LEAN_PATH" lean -o Audit3_Multiplicity.olean Audit3_Multiplicity.lean
LEAN_PATH="$PWD:$LEAN_PATH" lean -o Audit4_Simplicity.olean Audit4_Simplicity.lean
LEAN_PATH="$PWD:$LEAN_PATH" lean -o Audit5_ContourDefect.olean Audit5_ContourDefect.lean
LEAN_PATH="$PWD:$LEAN_PATH" lean -o WeilZeroConv.olean WeilZeroConv.lean
LEAN_PATH="$PWD:$LEAN_PATH" lean -o ZeroCounting.olean ZeroCounting.lean
LEAN_PATH="$PWD:$LEAN_PATH" lean -o ZeroCountingProof.olean ZeroCountingProof.lean
LEAN_PATH="$PWD:$LEAN_PATH" lean -o MultZeroCounting.olean MultZeroCounting.lean
LEAN_PATH="$PWD:$LEAN_PATH" lean WeilAudit.lean
LEAN_PATH="$PWD:$LEAN_PATH" lean Axioms.lean
```

## Theorems proved (namespace `WeilAudit`)

### Part 1 — a test function with prescribed nonzero `Φ` (`Audit1_TestFunction.lean`)

* `exists_Phi_ne_zero_critical_line (t0 : ℝ) : ∃ g : ℝ → ℝ, EvenRealTest g ∧ Phi g (1 / 2 + Complex.I * t0) ≠ 0`.
  Explicit witness: `cosTest t0 u = bump u * Real.cos (t0 * u)` where
  `bump : ContDiffBump (0 : ℝ)` has `rIn = 1`, `rOut = 2`.  Key lemmas:
  `cosTest_evenRealTest`, `integral_cosTest_mul_cos_pos`
  (`0 < ∫ u, bump u * cos²(t0 u)` via
  `Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero`), and
  `WeilEF.Phi_critical_line`.

### Part 2 — critical-line defect of `CritLineIntegrable` (`Audit2_CritLine.lean`)

* `zetaZeroMult (ρ : ℂ) : ℕ := analyticOrderNatAt riemannZeta ρ`;
  `zetaZeroMult_pos : NontrivialZero ρ → 0 < zetaZeroMult ρ`;
  `zetaZeroMult_spec : NontrivialZero ρ → ∃ g, AnalyticAt ℂ g ρ ∧ g ρ ≠ 0 ∧
     ∀ᶠ z in 𝓝 ρ, riemannZeta z = (z - ρ) ^ (zetaZeroMult ρ) * g z`.
* `eventually_norm_logDeriv_sub_center_le {ρ} (hρ : NontrivialZero ρ) :
     ∃ C ≥ 0, ∀ᶠ z in 𝓝[≠] ρ,
       ‖logDeriv riemannZeta z - (zetaZeroMult ρ : ℂ) / (z - ρ)‖ ≤ C`.
* `critLine_bigO_of_critical_zero`: if `ζ(1/2 + i t0) = 0` and `Φ_g(1/2 + i t0) ≠ 0`, then
  `(fun t => (t - t0)⁻¹) =O[𝓝[≠] t0] (fun t => (-logDeriv ζ (1/2+i t)) * Φ_g (1/2+i t))`.
* `not_integrable_critLine_of_critical_zero`: under the same hypotheses the
  `CritLineIntegrable` integrand is **not** `MeasureTheory.Integrable`.
* `not_intervalIntegrable_critLine_of_critical_zero`: it is not `IntervalIntegrable`
  on any non-trivial interval containing `t0`.
* `critLinePartial_eq_zero_of_critical_zero`: for `|t0| < T`,
  `WeilContour.critLinePartial g T = 0` (junk value of `intervalIntegral.integral_undef`).
* `critLineIntegrable_imp_no_critical_zero :
     WeilContour.CritLineIntegrable → ∀ t : ℝ, riemannZeta (1 / 2 + Complex.I * t) ≠ 0`.
* `zeroSet_eq_empty_of_critLineIntegrable_of_RH :
     CritLineIntegrable → RiemannHypothesis → ∀ T, zeroSet T = ∅`.

### Part 3 — multiplicity audit (`Audit3_Multiplicity.lean`, `Audit4_Simplicity.lean`)

Definitions:
* `SimpleNontrivialZeros : Prop := ∀ ρ : ℂ, NontrivialZero ρ → zetaZeroMult ρ = 1`.
* `zeroSide31Mult g T := Phi g 1 + Phi g 0 - ∑ ρ ∈ zeroSet T, (zetaZeroMult ρ : ℂ) * Phi g ρ`.
* `ExplicitFormula31Mult : Prop := ∀ g, EvenRealTest g →
     Tendsto (fun T => zeroSide31Mult g T) atTop (𝓝 ((primeSumGen g - archIntegral g : ℝ) : ℂ))`
  (the **multiplicity-corrected** explicit formula (3.1): contour residues carry the
  multiplicity `zetaZeroMult ρ`).
* `multiplicityDefect g T := ∑ ρ ∈ zeroSet T, ((zetaZeroMult ρ : ℂ) - 1) * Phi g ρ`.

Proved:
* `zeroSide31Mult_eq_zeroSide31_sub_defect`.
* `explicitFormula31_of_simple_of_mult :
     ExplicitFormula31Mult → SimpleNontrivialZeros → WeilEF.ExplicitFormula31`.
* `explicitFormula31Mult_of_simple :
     WeilEF.ExplicitFormula31 → SimpleNontrivialZeros → ExplicitFormula31Mult`.
* `explicitFormula31_of_mult_of_defect`, `explicitFormula31Mult_of_defect`,
  `explicitFormula31_iff_mult_of_defect` (the literal and corrected formulas are
  equivalent modulo vanishing of the defect).
* `explicitFormula31_iff_mult_of_simple`.
* `multiplicityDefect_convSelf_eq_of_RH`:
  under RH, `multiplicityDefect (convSelf f) T = ofReal (Σ_{ρ∈zeroSet T}
     ((zetaZeroMult ρ : ℝ) - 1) * (∫ u, f u * cos(ρ.im * u))²)`.
* `multiplicityDefect_convSelf_re_nonneg_of_RH`: under RH this defect is nonnegative.
* `not_tendsto_multiplicityDefect_convSelf_of_RH`: under RH, if `2 ≤ zetaZeroMult ρ0`
  and `Φ_f(ρ0) ≠ 0`, then `multiplicityDefect (convSelf f) T` does **not** tend to 0.
* **`simple_zeros_of_explicitFormula31_of_mult_of_RH`**:
  `ExplicitFormula31Mult → WeilEF.ExplicitFormula31 → RiemannHypothesis →
     ∀ ρ : ℂ, NontrivialZero ρ → zetaZeroMult ρ = 1`.
* **`explicitFormula31_iff_simple_of_mult_of_RH`**:
  `ExplicitFormula31Mult → RiemannHypothesis → (WeilEF.ExplicitFormula31 ↔ SimpleNontrivialZeros)`.
* `not_explicitFormula31_of_multipleZero_of_RH`:
  `ExplicitFormula31Mult → RiemannHypothesis → NontrivialZero ρ0 → 2 ≤ zetaZeroMult ρ0 →
     ¬ WeilEF.ExplicitFormula31`.

### Part 4 — literal `ContourShiftStrip` degenerates at critical-line zeros (`Audit5_ContourDefect.lean`)

* `tendsto_zeroSide31_of_critical_zero_of_hypotheses`:
  `WeilContour.MellinPerron → WeilContour.ContourShiftStrip →
   WeilContour.BallStripAgreement → ζ(1/2+i t0) = 0 → EvenRealTest g →
   Φ_g(1/2+i t0) ≠ 0 → Tendsto (fun T => zeroSide31 g T) atTop (𝓝 (primeSumGen g : ℂ))`.
  (Reason: `critLinePartial g T = 0` eventually, so the contour shift loses the
  archimedean term; `sum_strip_weighted` halves the strip sum.)
* `not_explicitFormula31_of_critical_zero_of_hypotheses`:
  adding `ExplicitFormula31` and `archIntegral g ≠ 0` gives `False`.

### Part 5 — unconditional multiplicity-weighted zero count (`MultZeroCounting.lean`)

* `WeilMultZC.analyticOrderAt_xiF_eq : NontrivialZero ρ →
     analyticOrderAt ZC.xiF ρ = (analyticOrderNatAt riemannZeta ρ : ℕ∞)`.
* `WeilMultZC.divisor_xiF_eq : NontrivialZero ρ → ρ ∈ closedBall 0 |r| →
     MeromorphicOn.divisor ZC.xiF (closedBall 0 |r|) ρ = (analyticOrderNatAt riemannZeta ρ : ℤ)`.
* **`WeilMultZC.multZeroCountingBound`**:
  `∃ C > 0, ∀ T ≥ 2, ((∑ ρ ∈ zeroSet T, analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ) ≤ C * T * log T`.
  This is the multiplicity-weighted Riemann–von Mangoldt bound.  The proof adapts m1's
  `ZC.zeroCountingBound` Jensen argument (the divisor sum of `ZC.xiF` is bounded by
  `Cg * R * log R / log 2`) and bounds the multiplicity-weighted finite sum over
  `zeroSet T` by the divisor finsum using `divisor_xiF_eq`.  It makes
  `MultZeroCountingBound` unconditional, which (via m4's
  `ballStripAgreementMult_of_multZeroCounting` and
  `explicitFormula31Mult_of_multZeroCounting_contourMult`) leaves only the
  multiplicity-corrected contour shift `ContourShiftMult` for `ExplicitFormula31Mult`.

## Remaining hypotheses (exact)

1. **Target A (`WeilZeroConv.ZeroCountingBound`)** — not addressed in this direction:
   `∃ C : ℝ, 0 < C ∧ ∀ T ≥ 2, (zeroSet T).card ≤ C * T * log T`.
   Owned by d1 (Jensen on ξ) and d6 (growth bounds).
2. **Literal Target B (`WeilEF.ExplicitFormula31`)** — not proved, and by
   `explicitFormula31_iff_simple_of_mult_of_RH` it is (given `ExplicitFormula31Mult`
   and RH) equivalent to `SimpleNontrivialZeros = ∀ ρ, NontrivialZero ρ →
   analyticOrderNatAt riemannZeta ρ = 1`, the open **simplicity of zeros** conjecture.
   The multiplicities enter because `WeilEF.zeroSet T` is `Set.Finite.toFinset`
   (a `Finset` of **distinct** zeros), while the residue of `-ζ'/ζ` at a zero `ρ` is
   `analyticOrderNatAt riemannZeta ρ`.
3. **`WeilContour.CritLineIntegrable`** — not provable unconditionally in the stated
   form: `critLineIntegrable_imp_no_critical_zero` shows it implies
   `∀ t, ζ(1/2 + i t) ≠ 0`; at a critical-line zero the integrand has a
   non-integrable `1/(t - γ)` singularity (Hardy's theorem, not formalised in Mathlib,
   says critical-line zeros exist).  The corrected object is the symmetric
   real-part truncation `critLineRePartial` (d4/d9, m4/m8).
4. **`WeilContour.ContourShiftStrip`** — as stated it has the same multiplicity defect
   and degenerates at critical-line zeros (Part 4 above).
5. **`WeilContour.BallStripAgreement`** — proved by m4 from `ZeroCountingBound`.

## Mathlib grep notes

* Available: `Mathlib/Analysis/Complex/JensenFormula.lean`
  (`AnalyticOnNhd.sum_divisor_le`, counts zeros with multiplicity),
  `Mathlib/Analysis/Complex/PhragmenLindelof.lean`,
  `Mathlib/NumberTheory/LSeries/RiemannZeta.lean`
  (`riemannZeta_one_sub`, `riemannZeta_neg_two_mul_nat_add_one`,
  `RiemannHypothesis`), `Mathlib/NumberTheory/LSeries/Nonvanishing.lean`
  (`riemannZeta_ne_zero_of_one_le_re`), `Mathlib/NumberTheory/LSeries/ZetaZeros.lean`
  (`isCompact_closedBall.inter_riemannZetaZeros_finite`),
  `Mathlib/Analysis/SpecialFunctions/NonIntegrable.lean`
  (`not_intervalIntegrable_of_sub_inv_isBigO_punctured`,
  `intervalIntegrable_sub_inv_iff`), `Mathlib/Analysis/Calculus/BumpFunction/Basic.lean`
  (`ContDiffBump`), `Mathlib/Analysis/Calculus/LogDeriv.lean` (`logDeriv_mul`,
  `logDeriv_fun_pow`), `Mathlib/Analysis/Analytic/Order.lean` /
  `Mathlib/Analysis/Calculus/FDeriv/Analytic.lean` (`AnalyticAt.analyticOrderAt_eq_natCast`,
  `AnalyticAt.deriv`), `Mathlib/Analysis/Asymptotics/Defs.lean` (`isBigO_iff`),
  `Mathlib/NumberTheory/Harmonic/ZetaAsymp.lean` (asymptotics only near `s = 1`,
  NOT vertical growth).
* Missing (as of this checkout): no growth bound for `ζ` on vertical lines or in
  `0 < Re s < 1` (no Euler–Maclaurin representation with error bounds, no
  convexity/Phragmén–Lindelöf bound for `ζ`), no argument principle / residue theorem
  in the form needed to count zeros from `∮ ζ'/ζ`, and no Hardy theorem (existence of
  critical-line zeros). These are the reasons Target A requires the dedicated growth
  work of d1/d6.

## Axioms output

`Axioms.lean` prints 32 lines, all of the form
`'WeilAudit.<name>' depends on axioms: [propext, Classical.choice, Quot.sound]`
(one line wraps; the set is unchanged).  See `axioms_output.txt`.

## What I did not do

* I did not prove `WeilZeroConv.ZeroCountingBound` (d1/d6).
* I did not prove `WeilEF.ExplicitFormula31` or `ExplicitFormula31Mult`
  (`ExplicitFormula31Mult` is the corrected target; its analytic proof is the
  d3/d4/d5/d9 assembly — MellinPerron and BallStripAgreement are already proved by
  m7/m4, the multiplicity-corrected contour shift is d5's `ContourShiftMult`,
  the real-part critical-line limit is d4/d9).
