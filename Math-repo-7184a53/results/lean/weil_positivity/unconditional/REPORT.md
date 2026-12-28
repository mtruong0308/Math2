# m6 report — Gauss's digamma representation and the unconditional archimedean identity (4.3)

## Outcome

`WeilArch.GaussDigamma` is **proved unconditionally**, hence so is the x-space archimedean
identity (4.3) `WeilEF.ArchimedeanIdentity`.

The complete standalone deliverable is

* `WeilArchimedeanIdentityUnconditional.lean` (3110 lines, `import Mathlib` only):
  lines 1–2503 are a verbatim copy of
  `results/lean/weil_positivity/leftovers/m3_archimedean/WeilArchimedeanIdentity.lean`
  (checked with `diff`), and lines 2504–3110 contain the new proof and its consequences.
  New theorems (all proved, no hypotheses):

  | line | theorem | statement |
  |---|---|---|
  | 3072 | `WeilArch.gaussDigamma` | `WeilArch.GaussDigamma` |
  | 3076 | `WeilArch.archGaussDigammaIntegral` | `Arch.GaussDigammaIntegral` |
  | 3080 | `WeilArch.archimedeanIdentity` | `WeilEF.ArchimedeanIdentity` |
  | 3085 | `WeilArch.archimedeanIdentity_general_unconditional` | `archIntegral g = archX g L` for every `EvenRealTest g` supported in `[-2L,2L]`, `L>0` |
  | 3090 | `WeilArch.weilQ_eq_geometric_unconditional` | `WeilQ f = geometricSide f L` from `ExplicitFormula` and `WeilConvergence` |
  | 3097 | `WeilArch.weil_criterion_geometric_unconditional` | `RiemannHypothesis ↔ GeometricPositivity` from `ExplicitFormula`, `WeilConvergence`, `WeilConverse` |

* `GaussDigammaProof.lean` (568 lines, `import Mathlib` only): the self-contained proof of the
  complex and real-part Gauss representations in namespace `GaussProof` (local `archK`), with no
  copy of the target file. Main theorem: `GaussProof.gaussDigamma`.

Nothing is hypothesised in the final theorems. The conditional theorems inherited verbatim
from the target file still take their `hG` argument as in the original file; they are applied
to the proved `WeilArch.gaussDigamma` in the new theorems above.

## Axioms

`lean WeilArchimedeanIdentityUnconditional.lean` prints (for the new theorems)

```
'WeilArch.gaussDigamma' depends on axioms: [propext, choice, Quot.sound]
'WeilArch.archGaussDigammaIntegral' depends on axioms: [propext, choice, Quot.sound]
'WeilArch.archimedeanIdentity' depends on axioms: [propext, choice, Quot.sound]
'WeilArch.archimedeanIdentity_general_unconditional' depends on axioms: [propext, choice, Quot.sound]
'WeilArch.weilQ_eq_geometric_unconditional' depends on axioms: [propext, choice, Quot.sound]
'WeilArch.weil_criterion_geometric_unconditional' depends on axioms: [propext, choice, Quot.sound]
```

(`choice` is `Classical.choice`.) Every `#print axioms` line in the file, including those
copied from the target file, is contained in `[propext, Classical.choice, Quot.sound]`.
There is no `sorry`, `admit`, `native_decide` or `axiom` declaration in either file.
`lean GaussDigammaProof.lean` prints the same three axioms for
`GaussProof.digamma_eq_integral`, `GaussProof.digamma_re_eq_archK_integral` and
`GaussProof.gaussDigamma`.

## Rebuild

From `.ultramath/smxv6hr2s/m6/`:

```
lean GaussDigammaProof.lean                    # exit 0
lean WeilArchimedeanIdentityUnconditional.lean # exit 0
```

Both use the prebuilt Mathlib on `LEAN_PATH`; no other local imports.

## Theorem list of `GaussDigammaProof.lean`

All are proved with no hypotheses beyond their explicit assumptions.

1. `tendsto_Gamma_sub_inv` (line 13):
   `Tendsto (fun t : ℝ => Gamma (t : ℂ) - (t : ℂ)⁻¹) (𝓝[>] 0) (𝓝 (-γ))`.
   Proof: `Gamma_add_one` writes `Γ(t) - 1/t = (Γ(1+t) - Γ(1))/t`; use
   `Complex.hasDerivAt_Gamma_one` and the slope limit `HasDerivAt.tendsto_slope_zero_right`.
2. `tendsto_Gamma_div_shift_slope` (line 46):
   `Tendsto (fun t : ℝ => (Gamma s / Gamma (s + t) - 1) / t) (𝓝[>] 0) (𝓝 (-(digamma s)))`
   for `0 < s.re`. Proof: `differentiableAt_Gamma` at `s` (`Re s > 0` gives `s ≠ -m`),
   chain rule, derivative of the reciprocal via `hasDerivAt_inv`, and
   `digamma = logDeriv Gamma = deriv Gamma / Gamma`.
3. `integrableOn_norm_cpow_sub_one_div` (line 81):
   `IntegrableOn (fun x => ‖(x:ℂ)^(s-1) - 1‖ / (1-x)) (Ioo 0 1)` for `0 < s.re`.
   Proof: on `(0,1/2]` bound `‖x^{s-1}-1‖/(1-x) ≤ 2 (x^{σ-1}+1)` (`σ = s.re`);
   on `[1/2,1)` the quotient is bounded by the MVT constant
   `D = ‖s-1‖ · max 1 ((1/2)^(σ-2))`; then use
   `intervalIntegral.integrableOn_Ioo_rpow_iff` for `x^(σ-1)` and integrability of constants.
4. `betaIntegral_sub_inv_eq_integral` (line 196):
   for `0 < t`, `betaIntegral s (t:ℂ) - (t:ℂ)⁻¹ =
   ∫ x in 0..1, ((x:ℂ)^(s-1) - 1) * (1 - (x:ℂ))^((t:ℂ)-1)`.
   Proof: `betaIntegral_convergent`, `intervalIntegral.integral_sub`, and
   `betaIntegral_eval_one_right` (with `betaIntegral_symm`) for `betaIntegral 1 t = 1/t`.
5. `tendsto_integral_cpow_sub_one` (line 215): dominated convergence as `t → 0⁺`
   of the integrand in 4 to `((x:ℂ)^(s-1) - 1)/(1 - (x:ℂ))` on `(0,1)`.
   Dominating function is 3; pointwise convergence uses
   `Real.rpow_def_of_pos` and `(1-x)^(t-1) ≤ (1-x)⁻¹` for `0<t<1`.
6. `tendsto_betaIntegral_sub_inv` (line 317):
   `Tendsto (fun t => betaIntegral s (t:ℂ) - (t:ℂ)⁻¹) (𝓝[>] 0) (𝓝 (-(digamma s) - γ))`.
   Proof: two limits of the same function: the algebraic limit from 1, 2 and
   `betaIntegral_eq_Gamma_mul_div`, and the integral limit from 4 and 5; uniqueness of limits
   (`tendsto_nhds_unique`).
7. `digamma_eq_integral` (line 365): the complex Gauss representation
   `digamma s = -(γ:ℂ) + ∫ x in 0..1, (1 - (x:ℂ)^(s-1))/(1 - (x:ℂ))` for `0 < s.re`.
8. `integrableOn_one_sub_cpow_div` (line 388): integrability of the integrand in 7 on `(0,1)`.
9. `digamma_re_eq_integral` (line 411):
   `(digamma s).re = -γ + ∫ x in Ioo 0 1, (1 - x^(s.re-1) * Real.cos (s.im * Real.log x))/(1-x)`.
   Proof: real part commutes with the integral (`Complex.reCLM.integral_comp_comm`), and
   `x^{s-1} = exp((s-1) log x)` gives real part `x^{σ-1} cos(τ log x)` via
   `Complex.cpow_def_of_ne_zero` and `Complex.exp_add_mul_I`.
10. `integral_one_sub_cpow_eq_archK` (line 462):
    `∫ x in Ioo 0 1, (1 - x^(-3/4) * Real.cos ((t/2) * Real.log x))/(1-x)
      = ∫ u in Ioi 0, archK t u`.
    Proof: change of variables `x = exp(-2u)` using
    `MeasureTheory.integral_image_eq_integral_abs_deriv_smul`; image of `Ioi 0` is `Ioo 0 1`,
    derivative norm `|-2 exp(-2u)| = 2 exp(-2u)`, and `(exp(-2u))^(-3/4) = exp(3u/2)`,
    `cos((t/2)(-2u)) = cos(tu)`.
11. `digamma_re_eq_archK_integral` (line 544): specialize 9 at `s = 1/4 + (t/2) I` and use 10.
12. `gaussDigamma` (line 557): `∀ t, (digamma (1/4 + (t/2) I)).re = -γ + ∫ x in Ioi 0, archK t x`.

## Route note (for swarm coordination)

The registered direction d4 was a Weierstrass-product / Mittag-Leffler route. After the
direction board filled, the formal proof actually implemented here is the **Beta-integral
route** (the pole `t → 0⁺` of `B(s,t) = Γ(s)Γ(t)/Γ(s+t)`), which is the direction later
registered as d3 by m3. This is reported so the swarm can avoid duplicating the work.
