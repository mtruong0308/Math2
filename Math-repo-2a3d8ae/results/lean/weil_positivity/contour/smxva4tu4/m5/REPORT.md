# m5 (direction d3) — Hadamard/Weil-1952 route: unconditional `ArchimedeanRe2Limit` and reduction to the Hadamard integral identity

## Outcome in one paragraph

I did **not** prove `WeilCritLineRe.ContourShiftReal` or `ContourShiftMult` unconditionally.
What is proved, in two compiling files (`ArchRe2.lean`, `HadamardReduction.lean`) with no
`sorry`/`admit`/`native_decide`/`axiom` and axioms contained in
`[propext, Classical.choice, Quot.sound]`:

1. **New unconditional theorem** `WeilHadamard.archimedeanRe2Limit : ArchimedeanRe2Limit`
   (the archimedean `Re s = 2` limit, which was a named hypothesis of the previous Hadamard
   reduction), proved via the complex Gauss digamma representation on `(0,1)`, Fourier
   inversion, Fubini and dominated convergence, plus the substitution `x = exp(-2u)`.
2. **Multiplicity-weighted summability** of the zero series `∑ m_ρ Φ_g(ρ)` (from Target A's
   multiplicity zero-counting bound) and convergence of the `zeroSet T` truncations.
3. **The single remaining hypothesis is named exactly**:
   `WeilHadamard.HadamardIntegralIdentity` (statement below). From it I prove
   `ExplicitFormula31Mult`, and equivalently `ContourShiftMult`; under
   `SimpleNontrivialZeros` this gives `ContourShiftReal` and `WeilEF.ExplicitFormula31`.
   Conversely `ContourShiftMult` (equivalently `ExplicitFormula31Mult`) implies
   `HadamardIntegralIdentity`, so this route reduces the whole target to that one classical
   analytic identity (the `Re s = 2` Fourier/Hadamard-product evaluation of `ξ'/ξ`).

## Files

| file | contents |
|---|---|
| `ArchRe2.lean` (new) | `digamma_eq_integral_Ioo`, `archRe2_kernel_eq`, `archIntegral_eq_Ioo`, `cpow_I_mul_eq_exp`, `tendsto_arch_general`, **`archimedeanRe2Limit : ArchimedeanRe2Limit`** |
| `HadamardReduction.lean` (new) | `mult_shell_sum_le`, `sum_zeroSet_mult_pow_le`, `sum_inv_sq_zeroSet_mult_le`, `summable_mult_inv_norm_sq_zeros`, `summable_mult_inv_one_add_norm_sq_zeros`, `summable_zeroMult_Phi`, `tendsto_sum_zeroSet_mult_Phi`, `explicitFormula31Mult_of_hadamard`, `hadamardIntegralIdentity_of_explicitFormula31Mult`, `hadamardIntegralIdentity_iff_explicitFormula31Mult`, `ballStripAgreementMult_unconditional`, `explicitFormula31Mult_of_contourShiftMult`, `contourShiftMult_of_explicitFormula31Mult`, `contourShiftMult_of_hadamard`, `contourShiftMult_iff_hadamardIntegralIdentity`, `contourShiftReal_of_hadamard_simple`, `explicitFormula31_of_hadamard_simple`, `explicitFormula_of_hadamard_simple` |
| `Axioms.lean`, `Axioms.out` | `#print axioms` for the 20 headline theorems (all `[propext, Classical.choice, Quot.sound]`) |
| base copies | `WeilEFBase.lean`, `Contour.lean`, `GaussDigammaProof.lean`, `WeilZeroConv.lean`, `ZeroCounting.lean`, `ZeroStructure.lean`, `XiBasic.lean`, `GrowthTest.lean`, `TopInt.lean`, `LambdaBound.lean`, `XiGrowth.lean`, `TargetA.lean`, `TargetAMultiplicity.lean`, `BallStripAgreement.lean`, `MellinPerron.lean`, `MultBasic.lean`, `BallStripMult.lean`, `CritLineRe.lean`, `CorrectedReduction.lean`, `MultOneSub.lean`, `CorrectedReductionMult.lean`, `Xi.lean`, `Summability.lean`, `FourierLaplace.lean`, `ArchUnconditional.lean`, `ArchE2.lean`, `MainTheorem.lean` (verbatim from `results/lean/weil_positivity/contour/`, except the two import renamings below) |

Adaptations of the copies (same mathematical content):
* `WeilZeroConv.lean` and `ArchUnconditional.lean`: `import weil_explicit_formula` renamed to
  `import WeilEFBase` (the top-level copy is the same file).
* `ArchUnconditional.lean`: its internal duplicate `namespace GaussProof ... end GaussProof`
  section (identical to `GaussDigammaProof.lean`) was replaced by `import GaussDigammaProof`,
  so that `ArchUnconditional`/`ArchE2`/`MainTheorem`/`ArchRe2` can be imported together with
  `CritLineRe`/`CorrectedReductionMult` without a duplicate-declaration clash. No statement
  other than the imports was changed.

## The exact remaining hypothesis

```lean
def WeilHadamard.HadamardIntegralIdentity : Prop :=
  ∀ g : ℝ → ℝ, EvenRealTest g →
    Tendsto (fun T : ℝ => (1 / (2 * Real.pi)) *
      ∫ t in (-T)..T, logDeriv xi (2 + Complex.I * (t : ℂ)) *
        Phi g (2 + Complex.I * (t : ℂ)))
      atTop (𝓝 ((1 / 2 : ℂ) * ∑' ρ : ℂ,
        if NontrivialZero ρ then
          (analyticOrderNatAt riemannZeta ρ : ℂ) * Phi g ρ
        else 0))
```

It is the classical Hadamard-product/Fourier-inversion evaluation of the `ξ'/ξ` integral along
`Re s = 2`. Mathlib has neither the Hadamard factorization of `ξ` nor the required termwise
integration estimates, so it is left as the single named hypothesis. It is *equivalent* to
the multiplicity-corrected explicit formula modulo the unconditional inputs
(`hadamardIntegralIdentity_iff_explicitFormula31Mult`,
`contourShiftMult_iff_hadamardIntegralIdentity`), so proving it is precisely the remaining
substantive theorem of this route.

## Main proved statements (all checked; see `Axioms.lean`)

Unconditional:
```lean
theorem WeilHadamard.archimedeanRe2Limit : ArchimedeanRe2Limit
theorem WeilHadamard.archIntegral_eq_Ioo {g} (hg : EvenRealTest g) :
  archIntegral g = (-Real.log Real.pi - Real.eulerMascheroniConstant) * g 0
    + ∫ x in Set.Ioo (0 : ℝ) 1, (g 0 - x ^ (-3 / 4 : ℝ) * g (Real.log x / 2)) / (1 - x)
theorem WeilHadamard.digamma_eq_integral_Ioo {s : ℂ} (hs : 0 < s.re) :
  Complex.digamma s = -(Real.eulerMascheroniConstant : ℂ)
    + ∫ x in Set.Ioo (0 : ℝ) 1, (1 - (x : ℂ) ^ (s - 1)) / (1 - (x : ℂ))
theorem WeilHadamard.tendsto_arch_general {F : ℝ → ℂ} (hF : ContDiff ℝ ∞ F)
    (hFc : HasCompactSupport F) (c lam : ℂ) :
  Tendsto (fun T : ℝ => (1 / (2 * Real.pi)) * ∫ t in (-T)..T,
      (c + lam * ∫ x in Set.Ioo (0 : ℝ) 1,
        (1 - (x : ℂ) ^ (Complex.I * (t : ℂ) / 2)) / (1 - (x : ℂ))) * fourierC F t)
    atTop (𝓝 (c * F 0 + lam * ∫ x in Set.Ioo (0 : ℝ) 1,
      (1 / (1 - (x : ℂ))) * (F 0 - F (-Real.log x / 2))))
theorem WeilHadamard.summable_zeroMult_Phi {g : ℝ → ℝ} (hg : EvenRealTest g) :
  Summable (fun ρ : ℂ => if NontrivialZero ρ then
    (analyticOrderNatAt riemannZeta ρ : ℂ) * Phi g ρ else 0)
theorem WeilHadamard.tendsto_sum_zeroSet_mult_Phi {g : ℝ → ℝ} (hg : EvenRealTest g) :
  Tendsto (fun T : ℝ => ∑ ρ ∈ zeroSet T,
      (analyticOrderNatAt riemannZeta ρ : ℂ) * Phi g ρ) atTop
    (𝓝 (∑' ρ : ℂ, if NontrivialZero ρ then
      (analyticOrderNatAt riemannZeta ρ : ℂ) * Phi g ρ else 0))
```

Reductions (everything except the stated hypothesis is discharged unconditionally):
```lean
theorem WeilHadamard.explicitFormula31Mult_of_hadamard
    (hHad : HadamardIntegralIdentity) : WeilCritLineRe.ExplicitFormula31Mult

theorem WeilHadamard.contourShiftMult_of_explicitFormula31Mult
    (hEF : WeilCritLineRe.ExplicitFormula31Mult) : WeilCritLineRe.ContourShiftMult

theorem WeilHadamard.contourShiftMult_of_hadamard
    (hHad : HadamardIntegralIdentity) : WeilCritLineRe.ContourShiftMult

theorem WeilHadamard.contourShiftReal_of_hadamard_simple
    (hHad : HadamardIntegralIdentity) (hS : WeilCritLineRe.SimpleNontrivialZeros) :
    WeilCritLineRe.ContourShiftReal

theorem WeilHadamard.explicitFormula31_of_hadamard_simple
    (hHad : HadamardIntegralIdentity) (hS : WeilCritLineRe.SimpleNontrivialZeros) :
    WeilEF.ExplicitFormula31

theorem WeilHadamard.explicitFormula_of_hadamard_simple
    (hHad : HadamardIntegralIdentity) (hS : WeilCritLineRe.SimpleNontrivialZeros) :
    WeilEF.ExplicitFormula

theorem WeilHadamard.hadamardIntegralIdentity_of_explicitFormula31Mult
    (hEF : WeilCritLineRe.ExplicitFormula31Mult) : HadamardIntegralIdentity

theorem WeilHadamard.hadamardIntegralIdentity_iff_explicitFormula31Mult :
    HadamardIntegralIdentity ↔ WeilCritLineRe.ExplicitFormula31Mult

theorem WeilHadamard.explicitFormula31Mult_of_contourShiftMult
    (hCS : WeilCritLineRe.ContourShiftMult) : WeilCritLineRe.ExplicitFormula31Mult

theorem WeilHadamard.contourShiftMult_iff_hadamardIntegralIdentity :
    WeilCritLineRe.ContourShiftMult ↔ HadamardIntegralIdentity
```

## Axioms

`Axioms.lean` prints `#print axioms` for the 20 headline theorems; every line is
`[propext, Classical.choice, Quot.sound]` (see `Axioms.out`). There is no `sorry`, `admit`,
`native_decide` or new `axiom` anywhere in the directory.

## Rebuild

```bash
cd .ultramath/smxva4tu4/m5
export LEAN_PATH="$PWD:$LEAN_PATH"
# leaves (Mathlib only)
lean -o GaussDigammaProof.olean GaussDigammaProof.lean
# base chain
for f in WeilEFBase ZeroStructure XiBasic GrowthTest TopInt Contour WeilZeroConv ZeroCounting \
         LambdaBound XiGrowth TargetA TargetAMultiplicity BallStripAgreement MellinPerron \
         MultBasic BallStripMult CritLineRe CorrectedReduction MultOneSub CorrectedReductionMult \
         Xi Summability FourierLaplace ArchUnconditional ArchE2 MainTheorem; do
  lean -o $f.olean $f.lean
done
# new files
lean -o ArchRe2.olean ArchRe2.lean
lean -o HadamardReduction.olean HadamardReduction.lean
lean Axioms.lean
```

## Honest limitations / what remains

* `ContourShiftMult` and `ContourShiftReal` are **not** proved unconditionally here.
* `ContourShiftReal` additionally needs simplicity of zeros (`SimpleNontrivialZeros`), as the
  audit of the previous round (`WeilAudit.simple_zeros_of_explicitFormula31_of_mult_of_RH`)
  shows it cannot be expected unconditionally without proving `RH ⇒ simplicity`.
* The remaining hypothesis of this direction is exactly `WeilHadamard.HadamardIntegralIdentity`
  (Hadamard-product/Fourier evaluation of `∫ (ξ'/ξ)(2+it) Φ_g(2+it) dt`); all archimedean,
  Mellin–Perron, zero-counting, summability and ball/strip inputs are proved unconditionally.
