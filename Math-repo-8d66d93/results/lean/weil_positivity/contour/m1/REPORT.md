# Member m1 report — swarm `smxv8777k` (direction d1)

## Outcome

* **Target A is closed unconditionally**: `ZC.zeroCountingBound : WeilZeroConv.ZeroCountingBound`
  is proved, with no `sorry`/`admit`/`native_decide`/`axiom`; `#print axioms` is
  `[propext, Classical.choice, Quot.sound]`.
* A multiplicity-weighted strengthening is also proved unconditionally:
  `ZC.multZeroCountingBound : ZC.MultZeroCountingBound`, and its drop-in form
  `ZC.multZeroCountingBound_WeilCritLineRe : WeilCritLineRe.MultZeroCountingBound`
  (same statement as member m4's `MultBasic.lean`).
* **Target B is reduced to three named propositions** (no new missing ingredient for the
  fourth, `BallStripAgreement`, which is discharged from our `ZeroCountingBound`):
  `ZC.explicitFormula31_of_hypotheses :
     WeilContour.MellinPerron → WeilContour.ContourShiftStrip →
     WeilContour.CritLineIntegrable → WeilEF.ExplicitFormula31`.
  The literal hypotheses `ContourShiftStrip` and `CritLineIntegrable` are *not* proved here;
  see “Remaining hypotheses” below for their exact statements and the known obstructions.

## Files (all in `.ultramath/smxv8777k/m1/`)

| file | provenance / contents |
|---|---|
| `weil_explicit_formula.lean` | verbatim copy of the base file (`WeilEF`, 1238 lines) |
| `WeilZeroConv.lean`, `ZeroCounting.lean` | verbatim copies of the base leftovers (`WeilZeroConv`) |
| `FM.lean` | bounds on `(hurwitzEvenFEPair 0).f_modif`: near 0 `‖f_modif x‖ ≤ C x²`, at ∞ `‖f_modif x‖ ≤ C exp(-p x)` |
| `GammaBound.lean` | `Real.Gamma σ ≤ exp(C σ log σ)` for `σ ≥ 1` (Euler integral + log-convexity) |
| `ZetaGrowth.lean` | Mellin-integral estimate `ZC.mellin_bound_uniform`; bound on `completedRiemannZeta₀` |
| `Growth.lean` | `ZC.completedRiemannZeta₀_bound`, `ZC.xiF_bound` for `xiF s = s(s-1)completedRiemannZeta₀ s + 1` |
| `ZeroCountingProof.lean` | **Target A**: `ZC.zeroCountingBound : WeilZeroConv.ZeroCountingBound` |
| `MultZeroCounting.lean` | multiplicity upgrade `ZC.multZeroCountingBound` |
| `Contour.lean` | copy of `leftovers/m4_contour/Contour.lean` (only change: `import WeilEFBase` → `import weil_explicit_formula`) |
| `BallStripAgreement.lean` | copy of member m4's `BallStripAgreement.lean` (`WeilBallStrip.ballStripAgreement_of_zeroCounting`) |
| `MultBasic.lean` | copy of member m4's `MultBasic.lean` (defines `WeilCritLineRe.MultZeroCountingBound`) |
| `MultForM4.lean` | instantiation `ZC.multZeroCountingBound_WeilCritLineRe` |
| `FinalAssembly.lean` | entry point collecting the unconditional results and the Target B implication |
| `AxiomCheck.lean`, `AxiomCheck2.lean`, `AxiomCheckFinal.lean` | `#print axioms` checks |

## Theorems proved

### Target A — unconditional

* `ZC.zeroCountingBound : WeilZeroConv.ZeroCountingBound`, i.e.
  ```
  ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
    ((WeilEF.zeroSet T).card : ℝ) ≤ C * T * Real.log T
  ```
* `ZC.zeroCountingBound_literal : WeilZeroConv.ZeroCountingBound`
  (`FinalAssembly.lean`).
* `ZC.weilConvergence_unconditional : WeilEF.WeilConvergence`
  (from `WeilZeroConv.weilConvergence_of_zeroCounting`).

### Multiplicity-weighted strengthening — unconditional

* `ZC.MultZeroCountingBound` :=
  ```
  ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
    ((∑ ρ ∈ WeilEF.zeroSet T, analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ)
      ≤ C * T * Real.log T
  ```
* `ZC.multZeroCountingBound : ZC.MultZeroCountingBound`.
* `ZC.analyticOrderAt_xiF_eq_zeta` and `ZC.divisor_xiF_eq_mult`: for `ρ` with
  `0 < ρ.re < 1`, `analyticOrderAt xiF ρ = analyticOrderAt riemannZeta ρ` and
  `divisor xiF (closedBall 0 r) ρ = (analyticOrderNatAt riemannZeta ρ : ℤ)`.
* `ZC.multZeroCountingBound_WeilCritLineRe : WeilCritLineRe.MultZeroCountingBound`
  (`MultForM4.lean`).

### Analytic growth estimates proved

* `ZC.f_modif_near_zero_bound`,
  `ZC.f_modif_atTop_bound` (`FM.lean`).
* `ZC.Gamma_le_one_Icc`, `ZC.Gamma_le_two_mul_rpow_self`,
  `ZC.Gamma_le_exp_mul_log` (`GammaBound.lean`):
  `∃ C > 0, ∀ σ ≥ 1, Real.Gamma σ ≤ Real.exp (C * σ * Real.log σ)`.
* `ZC.mellin_bound_uniform` (`ZetaGrowth.lean`):
  `∃ K > 0, ∀ u : ℂ, 0 ≤ u.re → ‖mellin P.f_modif u‖ ≤ Real.exp (K * (u.re + 2) * Real.log (u.re + 2))`.
* `ZC.completedRiemannZeta₀_bound` (`Growth.lean`):
  `∃ C > 0, ∀ s : ℂ, ‖completedRiemannZeta₀ s‖ ≤ Real.exp (C * (‖s‖ + 2) * Real.log (‖s‖ + 2))`.
* `ZC.xiF_bound` (`Growth.lean`):
  `∃ C > 0, ∀ s : ℂ, 2 ≤ ‖s‖ → ‖xiF s‖ ≤ Real.exp (C * ‖s‖ * Real.log ‖s‖)`.

### Target B — reduction proved

* `ZC.ballStripAgreement_unconditional : WeilContour.BallStripAgreement`
  (= `WeilBallStrip.ballStripAgreement_of_zeroCounting ZC.zeroCountingBound`).
* `ZC.explicitFormula31_of_hypotheses :
     WeilContour.MellinPerron → WeilContour.ContourShiftStrip →
     WeilContour.CritLineIntegrable → WeilEF.ExplicitFormula31`
  (= `WeilContour.explicitFormula31_of_hypotheses hMP hCS ballStripAgreement hCI`).
* `ZC.explicitFormula_of_hypotheses : ... → WeilEF.ExplicitFormula`
  (via `WeilEF.explicitFormula31_iff`).

## Remaining hypotheses for literal Target B (exact statements)

The following three propositions are the exact hypotheses of
`ZC.explicitFormula31_of_hypotheses` (definitions in `Contour.lean`, namespace `WeilContour`):

```
def MellinPerron : Prop :=
  ∀ g : ℝ → ℝ, EvenRealTest g → ∀ c : ℝ, 1 < c →
    Tendsto (fun T : ℝ => lineIntegralTrunc g c T) atTop
      (𝓝 ((primeSumGen g / 2 : ℝ) : ℂ))

def ContourShiftStrip : Prop :=
  ∀ g : ℝ → ℝ, EvenRealTest g → ∀ c : ℝ, 1 < c →
    Tendsto (fun T : ℝ =>
      lineIntegralTrunc g c T
        - (Phi g 1 - ∑ ρ ∈ stripSet T, zeroWeight ρ * Phi g ρ)
        - critLinePartial g T) atTop (𝓝 0)

def CritLineIntegrable : Prop :=
  ∀ g : ℝ → ℝ, EvenRealTest g →
    Integrable (fun t : ℝ =>
      (-logDeriv riemannZeta (1 / 2 + Complex.I * t)) * Phi g (1 / 2 + Complex.I * t))
```

(The fourth hypothesis `BallStripAgreement` of `WeilContour.explicitFormula31_of_hypotheses`
is proved unconditionally in `FinalAssembly.lean`.)

Remarks (from the swarm's audits, not formalized in this directory):
* `ContourShiftStrip` as written sums over the Finset `stripSet T` of **distinct** zeros,
  while the residue of `-ζ'/ζ` at a zero `ρ` carries its multiplicity; the multiplicity-corrected
  statement must use `analyticOrderNatAt riemannZeta ρ` (this is what separates the literal
  target from the multiplicity-corrected explicit formula).
* `CritLineIntegrable` fails if `ζ(1/2 + i γ) = 0` and `Φ g(1/2 + i γ) ≠ 0`, because
  `-ζ'/ζ(1/2+it) ~ -m/(i(t-γ))`; the symmetric principal value is the correct object.
Hence literal `ExplicitFormula31` is not expected to be provable unconditionally without
progress on simplicity of zeros / nonvanishing on the critical line; our unconditional
contribution is Target A, the multiplicity-weighted zero count, the growth estimates, and
the exact residual reduction above.

## What the grep of Mathlib found

* Jensen's inequality: `Analysis/Complex/JensenFormula.lean`,
  `AnalyticOnNhd.sum_divisor_le` (line 391) and `MeromorphicOn.divisor` API
  (`Analysis/Meromorphic/Divisor.lean`) — used.
* Completed zeta / functional equation: `NumberTheory/LSeries/RiemannZeta.lean`
  (`completedRiemannZeta`, `completedRiemannZeta₀`, `completedRiemannZeta₀_one_sub`,
  `riemannZeta_def_of_ne_zero`), `NumberTheory/LSeries/ZetaZeros.lean` — used.
* Mellin representation and kernel asymptotics: `Analysis/MellinTransform.lean`,
  `NumberTheory/LSeries/AbstractFuncEq.lean` (`WeakFEPair.Λ₀ = mellin P.f_modif`),
  `NumberTheory/LSeries/HurwitzZetaEven.lean` (`hurwitzEvenFEPair`,
  `isBigO_atTop_evenKernel_sub`) — used to bound `completedRiemannZeta₀` without Gamma bounds.
* Gamma: `Analysis/SpecialFunctions/Gamma/Basic.lean` (`Real.Gamma_eq_integral`),
  `BohrMollerup.lean` (`Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma`);
  **no** ready-made Gamma growth bound was found, so `GammaBound.lean` proves one.
* **No** growth bound for `ζ`, `1/ζ`, `ζ'/ζ`, or `completedRiemannZeta₀` was found in
  Mathlib (checked by grep); `ZetaGrowth.lean`/`Growth.lean` supply the completed-zeta/xi
  circle-growth bounds used for Jensen. (A file `Analysis/Complex/PhragmenLindelof.lean`
  exists in this Mathlib snapshot but was not needed/used here.)

## Axioms output

From `lean AxiomCheckFinal.lean`:

```
'ZC.zeroCountingBound_literal' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZC.multZeroCountingBound_literal' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZC.weilConvergence_unconditional' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZC.ballStripAgreement_unconditional' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZC.explicitFormula31_of_hypotheses' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZC.explicitFormula_of_hypotheses' depends on axioms: [propext, Classical.choice, Quot.sound]
```

(and likewise for `ZC.zeroCountingBound`, `ZC.multZeroCountingBound`,
`ZC.completedRiemannZeta₀_bound`, `ZC.xiF_bound`, `ZC.mellin_bound_uniform`,
`ZC.Gamma_le_exp_mul_log`). No `sorry`, `admit`, `native_decide`, or `axiom` occurs in
any file of this directory.

## Rebuild

From `.ultramath/smxv8777k/m1/`:

```bash
export LEAN_PATH="$PWD:$LEAN_PATH"
for f in weil_explicit_formula WeilZeroConv ZeroCounting FM GammaBound ZetaGrowth Growth \
         ZeroCountingProof MultZeroCounting Contour BallStripAgreement MultBasic \
         MultForM4 FinalAssembly; do
  lean -o $f.olean $f.lean
done
lean AxiomCheckFinal.lean
```

## Full assembly (multiplicity-corrected explicit formula)

Copied from member m4 (unmodified except imports, all compile in this directory):
`GaussDigammaProof.lean`, `MellinPerron.lean` (member m7's proof), `CritLineRe.lean`,
`BallStripMult.lean`, `MultOneSub.lean`, `CorrectedReduction.lean`,
`CorrectedReductionMult.lean`. These files contain no `sorry`/`admit`/`native_decide`/`axiom`.

`FullAssembly.lean` then proves (namespace `ZC`):

* `ZC.multZeroCountingBound_m4 : WeilCritLineRe.MultZeroCountingBound`.
* **`ZC.explicitFormula31Mult_of_contourShiftMult :
      WeilCritLineRe.ContourShiftMult → WeilCritLineRe.ExplicitFormula31Mult`**
  — the multiplicity-corrected Weil explicit formula (3.1) from the single named analytic
  input `WeilCritLineRe.ContourShiftMult`:
  ```
  ∀ g : ℝ → ℝ, EvenRealTest g → ∀ c : ℝ, 1 < c →
    Tendsto (fun T : ℝ =>
      lineIntegralTrunc g c T
        - (Phi g 1 - ∑ ρ ∈ stripSet T,
              zeroMult ρ * zeroWeight ρ * Phi g ρ)
        - (critLineRePartial g T : ℂ)) atTop (𝓝 0)
  ```
  where `zeroMult ρ = analyticOrderNatAt riemannZeta ρ`.
* `ZC.explicitFormulaMult_of_contourShiftMult : ContourShiftMult → ExplicitFormulaMult`.
* **`ZC.explicitFormula31_of_contourShiftMult_simple :
      WeilCritLineRe.SimpleNontrivialZeros → WeilCritLineRe.ContourShiftMult →
      WeilEF.ExplicitFormula31`**
  — the literal Target B (3.1) from simplicity of all nontrivial zeros plus
  `ContourShiftMult`.
* `ZC.explicitFormula_of_contourShiftMult_simple : ... → WeilEF.ExplicitFormula`.

Axioms outputs from `lean AxiomCheckFull.lean`:

```
'ZC.multZeroCountingBound_m4' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZC.explicitFormula31Mult_of_contourShiftMult' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZC.explicitFormulaMult_of_contourShiftMult' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZC.explicitFormula31_of_contourShiftMult_simple' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZC.explicitFormula_of_contourShiftMult_simple' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Rebuild of the full assembly (after the files above):

```bash
export LEAN_PATH="$PWD:$LEAN_PATH"
for f in weil_explicit_formula WeilZeroConv ZeroCounting FM GammaBound ZetaGrowth Growth \
         ZeroCountingProof MultZeroCounting Contour BallStripAgreement MultBasic \
         MultForM4 FinalAssembly GaussDigammaProof MellinPerron CritLineRe \
         BallStripMult MultOneSub CorrectedReduction CorrectedReductionMult FullAssembly; do
  lean -o $f.olean $f.lean
done
lean AxiomCheckFull.lean
```
