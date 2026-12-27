# Member m6 (direction d6) — report

## Outcome

**Target A is closed unconditionally**:

* `TargetA.zeroCountingBound : WeilZeroConv.ZeroCountingBound`
  (i.e. `∃ C > 0, ∀ T ≥ 2, ((WeilEF.zeroSet T).card : ℝ) ≤ C * T * Real.log T`),
* `TargetA.weilConvergence : WeilEF.WeilConvergence`
  (via the copied `WeilZeroConv.weilConvergence_of_zeroCounting`).

Both compile with only the standard axioms `[propext, Classical.choice, Quot.sound]` and no
`sorry`/`admit`/`native_decide`/`axiom`.

Additional unconditional results proved here:

* Mellin/circle growth bound for the entire xi function (§2 below),
* multiplicity-weighted zero counting bound `TargetA.exists_multiplicity_zeroCountingBound`,
* unconditional convergence of the distinct-zero and multiplicity-weighted zero sums
  `TargetA.exists_tendsto_zeroSum`, `TargetA.exists_tendsto_multiplicity_zeroSum`.

Target B (`WeilEF.ExplicitFormula31`) is **not** proved unconditionally here.  The reasons are
mathematical and are recorded precisely in §5: the base reduction
`WeilContour.explicitFormula31_of_hypotheses` (copied verbatim in `Contour.lean`) asks for
`CritLineIntegrable`, which is false whenever `ζ` has a zero on `Re s = 1/2` (it is refuted by
the non-integrability of `1/|t-γ|`), and the literal statement sums over *distinct* zeros in
`WeilEF.zeroSet T` while residues count multiplicity.  The exact remaining hypotheses are named
in §5.

## Files and declarations

All files are in this directory.  `WeilEFBase.lean`, `ZeroCounting.lean`, `Contour.lean` are
byte-identical copies of the repository base files
(`results/lean/weil_positivity/weil_explicit_formula.lean`,
`leftovers/m1_convergence/ZeroCounting.lean`, `leftovers/m4_contour/Contour.lean`);
`WeilZeroConv.lean` is a copy of `leftovers/m1_convergence/WeilZeroConv.lean` with only the
import line `import weil_explicit_formula` changed to `import WeilEFBase`.
`ZeroStructure.lean` is a verbatim copy of `results/lean/weil_positivity/zero_structure.lean`
(namespace `ZetaZeroStructure`).

### 1. `XiBasic.lean` (namespace `XiBasic`)

* `noncomputable def xi (s : ℂ) : ℂ := (1/2) * (s * (s - 1) * completedRiemannZeta₀ s + 1)`.
* `xi_zero : xi 0 = 1/2`, `xi_one : xi 1 = 1/2`,
  `differentiable_xi : Differentiable ℂ xi`, `analyticOnNhd_xi : AnalyticOnNhd ℂ xi univ`.
* `xi_eq_mul_completedRiemannZeta {s} (h0 : s ≠ 0) (h1 : s ≠ 1) :
    xi s = (1/2) * (s * (s - 1) * completedRiemannZeta s)`.
* `xi_one_sub (s) : xi (1 - s) = xi s`.
* `xi_eq_mul_GammaR_zeta {s} (h0 : s ≠ 0) (h1 : s ≠ 1) (hpos : 0 < s.re) :
    xi s = (1/2) * (s * (s - 1) * (Gammaℝ s * riemannZeta s))`.
* `xi_eq_zero_iff {ρ : ℂ} :
    xi ρ = 0 ↔ riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1`.

### 2. `AuxBounds.lean`, `IntegralBounds.lean`, `LambdaBound.lean`, `XiGrowth.lean`

These prove the growth estimate for `xi` from the Mellin representation
`completedRiemannZeta₀ s = (hurwitzEvenFEPair 0).Λ₀ (s/2) / 2`.

`AuxBounds.lean` (namespace `XiGrowthAux`), with `P := HurwitzZeta.hurwitzEvenFEPair 0`:

* `P_k : P.k = 1/2`, `P_eps : P.ε = 1`, `P_f0 : P.f₀ = 1`, `P_g0 : P.g₀ = 1`,
  `P_f (x) : P.f x = ↑(HurwitzZeta.evenKernel 0 x)`, `P_symm : P.symm = P`.
* `P_f_modif_eq_top {x} (hx : 1 < x) : P.f_modif x = P.f x - 1`.
* `P_f_modif_eq_bot {x} (hx0 : 0 < x) (hx1 : x < 1) :
    P.f_modif x = P.f x - Complex.ofReal (x ^ (-(1/2 : ℝ)))`.
* `P_f_modif_at_one : P.f_modif 1 = 0`.
* `exists_f_modif_top_bound : ∃ C > 0, ∃ p > 0, ∀ x, 1 ≤ x → ‖P.f_modif x‖ ≤ C * Real.exp (-p * x)`
  (exponential decay at `+∞`, from `HurwitzZeta.isBigO_atTop_evenKernel_sub`).
* `exists_f_modif_bot_bound : ∃ C > 0, ∀ x, 0 < x → x ≤ 1 → ‖P.f_modif x‖ ≤ C * x`
  (linear vanishing at `0`, from `WeakFEPair.hf_zero`).

`IntegralBounds.lean`:

* `integrableOn_pow_mul_exp_neg`, `integrableOn_rpow_mul_exp_neg_of_le_one`,
  `integrableOn_rpow_mul_exp_neg_of_nonneg` (integrability on `Ioi 0`/`Ioi 1`).
* `Gamma_le_exp_mul_log {ρ} (hρ : 1 ≤ ρ) : Real.Gamma ρ ≤ Real.exp (ρ * Real.log ρ)`
  (from log-convexity `Real.convexOn_Gamma` and `Nat.factorial_le_pow`).
* `integral_Ioi_one_rpow_exp_le_one`,
  `integral_Ioi_one_rpow_exp_le_of_gt_one`,
  `integral_Ioi_one_rpow_exp_le {p} (hp : 0 < p) :
    ∃ C > 0, ∀ ρ, 0 ≤ ρ → ∫ t in Ioi 1, t^(ρ-1) * exp(-p t) ≤ C * exp(C * ρ * log(ρ+2))`.

`LambdaBound.lean` (namespace `XiGrowthAux`):

* `P_Lambda0_eq_mellin (w) : P.Λ₀ w = mellin P.f_modif w`.
* `P_f_modif_top_isBigO`, `P_f_modif_bot_isBigO`,
  `P_mellinConvergent {w} (hw : -1 < w.re) : MellinConvergent P.f_modif w`.
* `P_Lambda0_bound_aux` (bound for `Re w ≥ 0` with explicit constants),
  `exists_Lambda0_bound_re_nonneg :
    ∃ C > 0, ∀ w : ℂ, 0 ≤ w.re → ‖P.Λ₀ w‖ ≤ Real.exp (C * (w.re + 2) * Real.log (w.re + 2))`,
  `exists_Lambda0_bound :
    ∃ C > 0, ∀ w : ℂ, ‖P.Λ₀ w‖ ≤ Real.exp (C * (|w.re| + 3) * Real.log (|w.re| + 3))`
  (the negative real part is reduced to the positive one by `P.functional_equation₀`).

`XiGrowth.lean` (namespace `XiBasic`):

* `completedRiemannZeta₀_eq_Lambda0 (s) : completedRiemannZeta₀ s = P.Λ₀ (s / 2) / 2`.
* `exists_completedRiemannZeta₀_bound :
    ∃ C > 0, ∀ s : ℂ, ‖completedRiemannZeta₀ s‖ ≤
      Real.exp (C * (‖s‖ + 3) * Real.log (‖s‖ + 3))`.
* `exists_xi_bound :
    ∃ C > 0, ∀ s : ℂ, 2 ≤ ‖s‖ →
      ‖xi s‖ ≤ Real.exp (C * (‖s‖ + 3) * Real.log (‖s‖ + 3))`.

### 3. `TargetA.lean` (namespace `TargetA`)

* `xi_eq_zero_iff_nontrivialZero {ρ} : XiBasic.xi ρ = 0 ↔ WeilEF.NontrivialZero ρ`
  (in the strip, `xi = (1/2) s(s-1) Γℝ(s) ζ(s)` and `Γℝ` is non-vanishing; the trivial zeros
  are excluded by `xi (1 - s) = xi s` and `riemannZeta_ne_zero_of_one_le_re`).
* `divisor_xi_eq {T} (hT : 0 ≤ T) {ρ} (hρ : ρ ∈ WeilEF.zeroSet T) :
    MeromorphicOn.divisor XiBasic.xi (Metric.closedBall 0 |T|) ρ =
      (analyticOrderNatAt XiBasic.xi ρ : ℤ)`.
* `divisor_xi_nat_ne_zero`, `one_le_divisor_xi` (the divisor is `≥ 1` at every zero in the
  ball; `analyticOrderAt ≠ ⊤` follows from the identity theorem and `xi 0 = 1/2`).
* **`zeroCountingBound : WeilZeroConv.ZeroCountingBound`** — proof: apply
  `AnalyticOnNhd.sum_divisor_le` (`Mathlib/Analysis/Complex/JensenFormula.lean`) to `xi` with
  centre `0`, radii `r = T`, `R = 2T`, and `M = exp(C (2T+3) log(2T+3))` from
  `XiBasic.exists_xi_bound`; bound the divisor sum from below by `card (zeroSet T)` using
  `one_le_divisor_xi`; simplify
  `log(M / ‖xi 0‖) / log 2 = (log 2 + C(2T+3) log(2T+3))/log 2 ≤ C' T log T`.
* **`weilConvergence : WeilEF.WeilConvergence`** (from
  `WeilZeroConv.weilConvergence_of_zeroCounting`).

### 4. `TargetAMultiplicity.lean`, `ZeroSumConvergence.lean` (namespace `TargetA`)

* `analyticOrderNatAt_xi_eq_zeta {ρ} (h0 : 0 < ρ.re) (h1 : ρ.re < 1) :
    analyticOrderNatAt XiBasic.xi ρ = analyticOrderNatAt riemannZeta ρ`.
* **`exists_multiplicity_zeroCountingBound :
    ∃ C > 0, ∀ T, 2 ≤ T →
      ∑ ρ ∈ WeilEF.zeroSet T, (analyticOrderNatAt riemannZeta ρ : ℝ) ≤ C * T * Real.log T`**
  (same Jensen estimate, but bounding the multiplicity sum directly).
* `im_lower_of_mem_annulus`, `add_one_div_two_pow_le`,
  `norm_weighted_sum_sub_le_dyadic` (weighted dyadic annulus estimate),
  `exists_tendsto_weighted_zeroSum`,
* **`exists_tendsto_zeroSum (hg : EvenRealTest g) :
    ∃ L : ℂ, Tendsto (fun T => ∑ ρ ∈ WeilEF.zeroSet T, Phi g ρ) atTop (𝓝 L)`**,
* **`exists_tendsto_multiplicity_zeroSum (hg : EvenRealTest g) :
    ∃ L : ℂ, Tendsto (fun T =>
        ∑ ρ ∈ WeilEF.zeroSet T, ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℂ) * Phi g ρ)
      atTop (𝓝 L)`**.

## Axiom audit

`Axioms.lean` (compiles with `LEAN_PATH="$PWD:$LEAN_PATH" lean Axioms.lean`) prints:

```
'XiBasic.xi_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'TargetA.zeroCountingBound' depends on axioms: [propext, Classical.choice, Quot.sound]
'TargetA.weilConvergence' depends on axioms: [propext, Classical.choice, Quot.sound]
'TargetA.analyticOrderNatAt_xi_eq_zeta' depends on axioms: [propext, Classical.choice, Quot.sound]
'TargetA.exists_multiplicity_zeroCountingBound' depends on axioms: [propext, Classical.choice, Quot.sound]
'TargetA.exists_tendsto_zeroSum' depends on axioms: [propext, Classical.choice, Quot.sound]
'TargetA.exists_tendsto_multiplicity_zeroSum' depends on axioms: [propext, Classical.choice, Quot.sound]
```

No `sorry`, `admit`, `native_decide` or `axiom` occurs in any file of this directory.

## Rebuild command

From this directory (`.ultramath/smxv8777k/m6/`):

```bash
export LEAN_PATH="$PWD:$LEAN_PATH"
lean -o ZeroStructure.olean ZeroStructure.lean
lean -o XiBasic.olean XiBasic.lean
lean -o AuxBounds.olean AuxBounds.lean
lean -o IntegralBounds.olean IntegralBounds.lean
lean -o LambdaBound.olean LambdaBound.lean
lean -o XiGrowth.olean XiGrowth.lean
lean -o WeilEFBase.olean WeilEFBase.lean
lean -o WeilZeroConv.olean WeilZeroConv.lean
lean -o ZeroCounting.olean ZeroCounting.lean
lean -o Contour.olean Contour.lean
lean -o TargetA.olean TargetA.lean
lean -o TargetAMultiplicity.olean TargetAMultiplicity.lean
lean -o ZeroSumConvergence.olean ZeroSumConvergence.lean
lean Axioms.lean
```

(A clean-room copy of these files was rebuilt from scratch; all steps exit 0.)

## 5. Target B: exact remaining hypotheses

In the copied base file `Contour.lean` (namespace `WeilContour`) the reduction is

```lean
theorem explicitFormula31_of_hypotheses
    (hMP : MellinPerron) (hCS : ContourShiftStrip)
    (hBS : BallStripAgreement) (hCI : CritLineIntegrable) :
    ExplicitFormula31
```

with

```lean
def MellinPerron : Prop :=
  ∀ g, EvenRealTest g → ∀ c, 1 < c →
    Tendsto (fun T => lineIntegralTrunc g c T) atTop
      (𝓝 ((primeSumGen g / 2 : ℝ) : ℂ))

def ContourShiftStrip : Prop :=
  ∀ g, EvenRealTest g → ∀ c, 1 < c →
    Tendsto (fun T => lineIntegralTrunc g c T
        - (Phi g 1 - ∑ ρ ∈ stripSet T, zeroWeight ρ * Phi g ρ)
        - critLinePartial g T) atTop (𝓝 0)

def BallStripAgreement : Prop :=
  ∀ g, EvenRealTest g →
    Tendsto (fun T => (∑ ρ ∈ stripSet T, Phi g ρ) - (∑ ρ ∈ zeroSet T, Phi g ρ))
      atTop (𝓝 0)

def CritLineIntegrable : Prop :=
  ∀ g, EvenRealTest g →
    Integrable (fun t : ℝ => (-logDeriv riemannZeta (1 / 2 + I * t)) * Phi g (1 / 2 + I * t))
```

Status of these hypotheses (as established by the swarm; see the board findings):

* `MellinPerron`: proved unconditionally by member m7
  (`.ultramath/smxv8777k/m7/MellinPerron.lean`, `WeilMP.mellinPerron`).
* `BallStripAgreement`: follows from `ZeroCountingBound` (member m4,
  `BallStripAgreement.lean`); since `TargetA.zeroCountingBound` above is unconditional, this is
  unconditional too.
* `CritLineIntegrable`: **false** whenever `ζ` has a zero on `Re s = 1/2`.  At a zero
  `ρ = 1/2 + iγ` of order `m`, `(-logDeriv ζ)(1/2 + it) = -i m/(t-γ) + O(1)`, whose modulus is
  `m/|t-γ|`, not locally integrable in `t`; and `Φ g (1/2+iγ) ≠ 0` for suitable `g`
  (m3 finding f8, m8 finding f3).  The correct replacement is the real-part/symmetric
  critical-line integral (`ContourShiftReal`/`ContourShiftMult` in m4's
  `CorrectedReduction.lean`, and `critLinePV` in m8's `CritLineFix.lean`), for which the
  truncated identity `2 * critLineRePartial g T → archIntegral g` is proved unconditionally by
  m4/m8.
* `ContourShiftStrip`: also mixes *distinct* zeros (`Finset` `stripSet T`) with residues, which
  count multiplicity `analyticOrderNatAt ζ ρ`; and `critLinePartial g T` is the Bochner
  interval integral of a non-integrable function (which Mathlib defines as `0` when `T` is past
  a critical-line zero).  The corrected statement is `WeilCritLineRe.ContourShiftMult`
  (multiplicity weights, `critLineRePartial`), or `ContourShiftReal` under simplicity of zeros
  (`SimpleNontrivialZeros`).
* `ExplicitFormula31` itself sums over distinct zeros `zeroSet T`; under the
  multiplicity-corrected formula it would force all nontrivial zeros to be simple (m3 finding
  f9), which is open.

Hence the literal `WeilEF.ExplicitFormula31` is not closed here; the precise missing analytic
input is the corrected contour shift (`ContourShiftMult`, or `ContourShiftReal` together with
simplicity).  Everything else in the chain (`ZeroCountingBound`, `MellinPerron`,
`BallStripAgreement`, `2 * critLineRePartial → archIntegral`, convergence of both zero sums)
is now unconditional.
